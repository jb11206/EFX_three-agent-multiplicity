import MinimumMultiplicity.AllocationTheory.ForcedMiddle
import MinimumMultiplicity.AllocationTheory.RigidPair
namespace AllocationTheory.AllInventory
variable {k : Nat}
local notation "Gg" => Fin (k+3)
local notation "Pay" => (Agent → Gg → ℝ)
local notation "Bundles" => (Agent → Finset Gg)
structure TerminalData (v : Pay) (X : Bundles) (i : Agent) (g : Gg) : Prop where
  mem : g∈X 2
  least : ∀ t∈X 2, v i g≤v i t
  overP : val (v i) (X 0)<val (v i) ((X 2).erase g)
  overQ : val (v i) (X 1)<val (v i) ((X 2).erase g)
  move : val (v i) ((X 2).erase g)<val (v i) (insert g (X 0))

theorem terminal_data (v : Pay) (hp : Positive v) (X : Bundles) (hX : Admissible v X)
    (xy : val (v 0) (X 0)<val (v 0) (X 1))
    (max : ∀ W, Admissible v W → potential v W≤potential v X)
    (fail : ¬MatchingPattern (fun i j => Accepts v i X j)) :
    ∃ g t, TerminalData v X 1 g ∧ TerminalData v X 2 t := by
  have nn : ∀ i g, 0 ≤ v i g := fun i g => (hp i g).le
  have nog := failed_matching_pattern (fun i p => Accepts v i X p) hX.2.1 hX.2.2.1 hX.2.2.2
    (exists_accepts v nn 1 X) (exists_accepts v nn 2 X) fail
  have run (i : Agent) (ext : i=1 ∨ i=2)
      (w : Accepts v i X 2 ∧ ¬Accepts v i X 0 ∧ ¬Accepts v i X 1) :
      ∃ g,TerminalData v X i g := by
    obtain ⟨g,mg,mn,a,b⟩ := least_head_dominates v hp X i w.1 w.2.1 w.2.2
    refine ⟨g,mg,mn,a,b,?_⟩;by_contra no
    obtain ⟨W,fw,inc⟩ := first_case_improves v hp X hX xy i ext g mg b (le_of_not_gt no)
    exact (not_lt_of_ge (max W fw)) inc
  obtain ⟨g,mg⟩ := run 1 (Or.inl rfl) nog.1
  obtain ⟨t,mt⟩ := run 2 (Or.inr rfl) nog.2
  exact ⟨g,t,mg,mt⟩

def TwoWith (v : Pay) (middle : Finset Gg) : Prop :=
  ∃ X Y, Full X ∧ EFX v X ∧ Full Y ∧ EFX v Y ∧ X 0=middle ∧ Y 0=middle ∧ X≠Y

theorem pair_of_terminals (v : Pay) (hp : Positive v) (middle : Finset Gg)
    (a : SecondTerminal v middle) (b : SecondTerminal (rowPrice flip12 v) middle) : TwoWith v middle := by
  classical
  obtain ⟨X,fx,ex,xq,a12⟩ := a
  obtain ⟨Y,fy,ey,yq,a21⟩ := b
  let W := reorder Y flip12.symm
  have fw : Full W := full_reorder _ fy _
  have ew : EFX v W := fair_back _ _ ey
  have zero : flip12.symm 0=0 := flip12.injective (by rw [Equiv.apply_symm_apply];rfl)
  have mid : W 0=middle := by simpa [W,reorder,zero] using yq
  by_cases ne : X≠W
  · exact ⟨X,W,fx,ex,fw,ew,xq,mid,ne⟩
  have eq : X=W := not_ne_iff.mp ne
  have a21' : Accepts v 2 X 1 := by
    rw [eq];apply (accepts_reorder ..).mpr
    have one : flip12.symm 1=2 := flip12.injective (by rw [Equiv.apply_symm_apply];rfl)
    rw [one];exact a21
  have acc : ∀ i, Accepts v i X (flip12 i) := by
    intro i;fin_cases i
    · exact ex 0
    · exact a12
    · exact a21'
  refine ⟨X,reorder X flip12,fx,ex,full_reorder X fx _,fair_reordered v X flip12 acc,xq,xq,?_⟩
  intro same
  have bad := receipt_injective v hp X fx ex (show X 1=X 2 from congrFun same 1)
  exact (by decide : (1:Agent)≠2) bad

theorem two_in_terminal_middle (v : Pay) (hp : Positive v) (X : Bundles) (hX : Admissible v X)
    (xy : val (v 0) (X 0)<val (v 0) (X 1))
    (max : ∀ W, Admissible v W → potential v W≤potential v X)
    {g t : Gg} (dg : TerminalData v X 1 g) (dt : TerminalData v X 2 t) :
    TwoWith v (X 1) := by
  have first : SecondTerminal v (X 1) := by
    rcases second_case_or_improves v hp X hX xy g t dg.mem dt.mem dg.overQ dt.overQ dg.move dt.move with H|⟨W,ad,inc⟩
    · exact H
    · exact False.elim ((not_lt_of_ge (max W ad)) inc)
  let w := rowPrice flip12 v
  have aw := (flip12_admissible v X).mpr hX
  have second : SecondTerminal w (X 1) := by
    rcases second_case_or_improves w (fun i a => hp (flip12 i) a) X aw xy t g dt.mem dg.mem dt.overQ dg.overQ dt.move dg.move with H|⟨W,ad,inc⟩
    · exact H
    · exact False.elim ((not_lt_of_ge (max W ((flip12_admissible v W).mp ad))) inc)
  exact pair_of_terminals v hp _ first second
end AllocationTheory.AllInventory
