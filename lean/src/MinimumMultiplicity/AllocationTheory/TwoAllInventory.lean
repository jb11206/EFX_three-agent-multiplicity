import MinimumMultiplicity.AllocationTheory.AllInventoryExistence

namespace AllocationTheory.AllInventory
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "P" => (Agent → G → ℝ)
local notation "B" => (Agent → Finset G)

def Unique (v : P) := ∀ X Y, Full X → EFX v X → Full Y → EFX v Y → X=Y
def UniqueAt (v : P) (i : Agent) := ∀ X Y, Full X → EFX v X → Full Y → EFX v Y → X i=Y i → X=Y
def Alternate (v : P) (i : Agent) : Prop :=
  ∃ Y, Full Y ∧ EFX v Y ∧ ∃ j, j ≠ i ∧ Accepts v i Y j

theorem nonempty_receipts (v : P) (hp : Positive v) (X : B) (full : Full X) (fair : EFX v X) :
    ∀ i, (X i).Nonempty := by
  classical
  intro i;by_contra empty
  have ei : X i = ∅ := Finset.not_nonempty_iff_eq_empty.mp empty
  have one (j : Agent) (a b : G) (ma : a∈X j) (mb : b∈X j) : a=b := by
    by_contra ne
    have high := val_pos (v i) (hp i) ((X j).erase a) ⟨b,Finset.mem_erase.mpr ⟨Ne.symm ne,mb⟩⟩
    have cut := fair i j a ma
    rw [ei,val_empty] at cut
    exact (not_lt_of_ge cut) high
  let pick (j : Agent) : G := ⟨j.val,by have := j.isLt;omega⟩
  let owner (j : Agent) := (full.2 (pick j) (Finset.mem_univ _)).choose
  have owns (j : Agent) : pick j ∈ X (owner j) := (full.2 (pick j) (Finset.mem_univ _)).choose_spec.1
  have inj : Function.Injective owner := by
    intro a b eq
    have same := one (owner b) (pick a) (pick b) (eq ▸ owns a) (owns b)
    exact Fin.ext (congrArg (fun g : G => g.val) same)
  obtain ⟨j,hj⟩ := (Finite.injective_iff_surjective.mp inj) i
  have bad := owns j
  rw [hj,ei] at bad;exact Finset.notMem_empty _ bad

theorem receipt_injective (v : P) (hp : Positive v) (X : B) (full : Full X) (fair : EFX v X) :
    Function.Injective X := by
  intro i j eq;obtain ⟨g,hg⟩ := nonempty_receipts v hp X full fair i
  exact full_owner_unique X full hg (eq ▸ hg)

def rowPrice (p : Equiv.Perm Agent) (v : P) : P := fun a => v (p a)
theorem fair_back (v : P) (p : Equiv.Perm Agent) {X : B} (fair : EFX (rowPrice p v) X) :
    EFX v (reorder X p.symm) := by
  intro i j g mem
  simpa only [rowPrice,reorder,Equiv.apply_symm_apply] using fair (p.symm i) (p.symm j) g mem

theorem unique_reprice (v : P) (p : Equiv.Perm Agent) (u : Unique v) : Unique (rowPrice p v) := by
  intro X Y fx ex fy ey
  have eq := u _ _ (full_reorder X fx p.symm) (fair_back v p ex)
    (full_reorder Y fy p.symm) (fair_back v p ey)
  funext a
  simpa only [reorder,Equiv.symm_apply_apply] using congrFun eq (p a)

theorem alternate_back (v : P) (p : Equiv.Perm Agent) (i : Agent) (al : Alternate (rowPrice p v) i) :
    Alternate v (p i) := by
  obtain ⟨X,full,fair,j,diff,other⟩ := al
  refine ⟨reorder X p.symm,full_reorder X full _,fair_back v p fair,p j,p.injective.ne diff,?_⟩
  apply (accepts_reorder _ _ _ _ _).mpr
  simpa only [Equiv.symm_apply_apply,Accepts,rowPrice] using other

theorem matched_alternate (v : P) (X : B) (ok : Admissible v X)
    (hm : MatchingPattern (fun i j => Accepts v i X j)) : Alternate v 0 := by
  have make (p : Equiv.Perm Agent) (acts : ∀ i, Accepts v i X (p i)) : Alternate v 0 := by
    have w : ∃ j, j≠p 0 ∧ Accepts v 0 X j := by
      by_cases a : p 0=0
      · exact ⟨1,by rw [a];decide,ok.2.2.1⟩
      · exact ⟨0,Ne.symm a,ok.2.1⟩
    obtain ⟨j,distinct,acc⟩ := w
    refine ⟨reorder X p,full_reorder X ok.1 _,fair_reordered v X p acts,p.symm j,?_,?_⟩
    · intro eq;exact distinct (by simpa using congrArg p eq)
    · apply (accepts_reorder _ _ _ _ _).mpr;simpa using acc
  rcases hm with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · apply make (Equiv.ofBijective ![0,1,2] (by decide));intro i;fin_cases i <;> assumption
  · apply make (Equiv.ofBijective ![0,2,1] (by decide));intro i;fin_cases i <;> assumption
  · apply make (Equiv.ofBijective ![1,0,2] (by decide));intro i;fin_cases i <;> assumption
  · apply make (Equiv.ofBijective ![1,2,0] (by decide));intro i;fin_cases i <;> assumption

noncomputable abbrev flip12 : Equiv.Perm Agent := Equiv.ofBijective ![0,2,1] (by decide)

theorem terminal_collision_at (v : P) (hp : Positive v) (middle : Finset G) (u : UniqueAt v 0)
    (a : SecondTerminal v middle) (b : SecondTerminal (rowPrice flip12 v) middle) : False := by
  obtain ⟨X,fx,ex,xmid,a12⟩ := a
  obtain ⟨Y,fy,ey,ymid,a21⟩ := b
  have idx : flip12.symm 0=0 := flip12.injective (by rw [Equiv.apply_symm_apply];rfl)
  have mid : X 0=(reorder Y flip12.symm) 0 := by simp only [reorder,idx,xmid,ymid]
  have same := u X (reorder Y flip12.symm) fx ex (full_reorder Y fy _) (fair_back _ _ ey) mid
  have a21' : Accepts v 2 X 1 := by
    rw [same];apply (accepts_reorder ..).mpr
    have zz : flip12.symm 1 = 2 := flip12.injective (by rw [Equiv.apply_symm_apply];rfl)
    rw [zz];exact a21
  have acc : ∀ i, Accepts v i X (flip12 i) := by
    intro i;fin_cases i
    · exact ex 0
    · exact a12
    · exact a21'
  have bad := u _ _ fx ex (full_reorder X fx flip12) (fair_reordered v X flip12 acc) rfl
  have diff := receipt_injective v hp X fx ex (show X 1=X 2 from congrFun bad 1)
  exact (by decide : (1 : Agent)≠2) diff
theorem terminal_collision (v : P) (hp : Positive v) (middle : Finset G) (u : Unique v)
    (a : SecondTerminal v middle) (b : SecondTerminal (rowPrice flip12 v) middle) : False :=
  terminal_collision_at v hp middle (fun X Y fx ex fy ey _ => u X Y fx ex fy ey) a b
end AllocationTheory.AllInventory
