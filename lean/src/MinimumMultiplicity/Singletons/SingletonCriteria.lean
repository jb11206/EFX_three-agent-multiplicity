import MinimumMultiplicity.ValuationTools.TwoSingletonsPhysical
import MinimumMultiplicity.AllocationTheory.CertifiedTwo
import MinimumMultiplicity.AllocationTheory.TwoRowCompletion

namespace AllocationTheory.BareSpecial
open AllocationTheory.AllInventory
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

end AllocationTheory.BareSpecial

namespace AllocationTheory.BareSpecial
open AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "Gg" => Fin (k+3)
local notation "Pay" => (Agent → Gg → ℝ)
local notation "Bundles" => (Agent → Finset Gg)

def FloorAlternate (v : Pay) (i : Agent) (Y : Bundles) (b : ℝ) :=
  ∃ j, j≠i ∧ Accepts v i Y j ∧ b≤val (v i) (Y i) ∧ b≤val (v i) (Y j)
theorem matched_at_potential (v : Pay) (X : Bundles) (hX : Admissible v X)
    (hm : MatchingPattern (fun i j => Accepts v i X j)) :
    ∃ Y, Full Y ∧ EFX v Y ∧ FloorAlternate v 0 Y (potential v X) := by
  have mk (p : Equiv.Perm Agent) (act : ∀ i,Accepts v i X (p i)) (special : p 0=0 ∨ p 0=1) :
      ∃ Y, Full Y ∧ EFX v Y ∧ FloorAlternate v 0 Y (potential v X) := by
    let Y := reorder X p
    have li : potential v X≤val (v 0) (X 0) := min_le_left _ _
    have ri : potential v X≤val (v 0) (X 1) := min_le_right _ _
    have target (u : Agent) (ne : u≠p 0) (a : Accepts v 0 X u)
        (bill : potential v X≤val (v 0) (X u)) (own : potential v X≤val (v 0) (X (p 0))) :
        FloorAlternate v 0 Y (potential v X) := by
      refine ⟨p.symm u,?_,(accepts_reorder v 0 X p _).mpr (by simpa using a),own,?_⟩
      · intro eq;exact ne (by simpa using congrArg p eq)
      · simpa [Y,reorder] using bill
    refine ⟨Y,full_reorder X hX.1 p,fair_reordered v X p act,?_⟩
    rcases special with a|b
    · exact target 1 (by rw[a];decide) hX.2.2.1 ri (by rw [a];exact li)
    · exact target 0 (by rw[b];decide) hX.2.1 li (by rw [b];exact ri)
  rcases hm with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · exact mk (Equiv.ofBijective ![0,1,2] (by decide)) (by intro i;fin_cases i <;> assumption) (Or.inl rfl)
  · exact mk (Equiv.ofBijective ![0,2,1] (by decide)) (by intro i;fin_cases i <;> assumption) (Or.inl rfl)
  · exact mk (Equiv.ofBijective ![1,0,2] (by decide)) (by intro i;fin_cases i <;> assumption) (Or.inr rfl)
  · exact mk (Equiv.ofBijective ![1,2,0] (by decide)) (by intro i;fin_cases i <;> assumption) (Or.inr rfl)

def MaximalPotential (v : Pay) (b : ℝ) := ∃ X, Admissible v X ∧ b=potential v X ∧
    ∀ Y, Admissible v Y → potential v Y≤b

theorem maximal_priced_dichotomy (v : Pay) (hp : Positive v) (gen : DistinctRow (v 0)) :
    ∃ b, MaximalPotential v b ∧
      ((∃ Y, Full Y ∧ EFX v Y ∧ FloorAlternate v 0 Y b) ∨
       ∃ Q : Finset Gg, b<val (v 0) Q ∧ TwoWith v Q) := by
  obtain ⟨X,hX,_,xy,max⟩ := maximal_admissible_ordered v hp gen
  refine ⟨potential v X,⟨X,hX,rfl,max⟩,?_⟩
  by_cases hmat : MatchingPattern (fun i j => Accepts v i X j)
  · left;exact matched_at_potential v X hX hmat
  · right;obtain ⟨g,t,dg,dt⟩ := terminal_data v hp X hX xy max hmat
    exact ⟨X 1,by rw [potential,min_eq_left xy.le];exact xy,two_in_terminal_middle v hp X hX xy max dg dt⟩

end AllocationTheory.BareSpecial

namespace AllocationTheory.BareSpecial
open AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

structure ExhaustivePair (v : Price) (X Y : Bills) : Prop where
  fullX : Full X
  fairX : EFX v X
  fullY : Full Y
  fairY : EFX v Y
  different : X ≠ Y
  exhaust : ∀ Z : Bills, Full Z → EFX v Z → Z = X ∨ Z = Y

def NoCommonPackets (X Y : Bills) : Prop := ∀ i j, X i ≠ Y j

theorem ExhaustivePair.swap {v : Price} {X Y : Bills}
    (c : ExhaustivePair v X Y) : ExhaustivePair v Y X :=
  ⟨c.fullY,c.fairY,c.fullX,c.fairX,c.different.symm,fun Z f e => (c.exhaust Z f e).symm⟩

theorem ExhaustivePair.relabel {v : Price} {X Y : Bills}
    (c : ExhaustivePair v X Y) (p : Equiv.Perm Agent) :
    ExhaustivePair (rowPrice p v) (reorder X p) (reorder Y p) := by
  have rpt (Z : Bills) (e : EFX v Z) : EFX (rowPrice p v) (reorder Z p) := by
    intro i j g hm
    exact e (p i) (p j) g hm
  have undo (Z : Bills) : reorder (reorder Z p.symm) p = Z := by
    funext j
    simp [reorder]
  refine ⟨full_reorder X c.fullX p,rpt X c.fairX,
    full_reorder Y c.fullY p,rpt Y c.fairY,?_,?_⟩
  · intro eq
    apply c.different
    funext j
    simpa [reorder] using congrFun eq (p.symm j)
  · intro Z full fair
    rcases c.exhaust (reorder Z p.symm) (full_reorder Z full p.symm)
      (fair_back v p fair) with left | right
    · exact Or.inl ((undo Z).symm.trans (congrArg (fun T => reorder T p) left))
    · exact Or.inr ((undo Z).symm.trans (congrArg (fun T => reorder T p) right))

theorem ExhaustivePair.no_repeat_zero {v : Price} {X Y : Bills}
    (c : ExhaustivePair v X Y) (move : X 0 ≠ Y 0) :
    ∀ K, ¬ TwoWith v K := by
  intro K h
  obtain ⟨P,Q,fp,ep,fq,eq,pk,qk,neq⟩ := h
  rcases c.exhaust P fp ep with rfl | rfl <;> rcases c.exhaust Q fq eq with rfl | rfl
  · exact neq rfl
  · exact move (pk.trans qk.symm)
  · exact move (qk.trans pk.symm)
  · exact neq rfl

theorem every_moving_ordered_maximum_matches
    (v : Price) (hp : Positive v) {X Y : Bills}
    (c : ExhaustivePair v X Y) (move : X 0 ≠ Y 0)
    (W : Bills) (ad : Admissible v W)
    (order : val (v 0) (W 0) < val (v 0) (W 1))
    (max : ∀ T, Admissible v T → potential v T ≤ potential v W) :
    MatchingPattern (fun i j => Accepts v i W j) := by
  by_contra fail
  obtain ⟨g,t,dg,dt⟩ := terminal_data v hp W ad order max fail
  exact c.no_repeat_zero move _ (two_in_terminal_middle v hp W ad order max dg dt)

theorem maximal_potential_unique {v : Price} {a b : ℝ}
    (am : MaximalPotential v a) (bm : MaximalPotential v b) : a = b := by
  obtain ⟨U,au,ua,gu⟩ := am
  obtain ⟨V,bv,vb,gv⟩ := bm
  exact le_antisymm (ua ▸ gv U au) (vb ▸ gu V bv)

theorem ExhaustivePair.exists_maximum_quote {v : Price} {X Y : Bills}
    (hp : Positive v) (gen : DistinctRow (v 0))
    (c : ExhaustivePair v X Y) (move : X 0 ≠ Y 0) :
    ∃ b, MaximalPotential v b ∧ (FloorAlternate v 0 X b ∨ FloorAlternate v 0 Y b) := by
  obtain ⟨b,max,⟨Z,fz,ez,quote⟩|⟨T,_,pair⟩⟩ := maximal_priced_dichotomy v hp gen
  · refine ⟨b,max,?_⟩
    rcases c.exhaust Z fz ez with rfl|rfl
    · exact Or.inl quote
    · exact Or.inr quote
  · exact False.elim (c.no_repeat_zero move T pair)

theorem accepted_pair_le_maximum (v : Price) {b : ℝ} (max : MaximalPotential v b)
    (Z : Bills) (full : Full Z) (fair : EFX v Z)
    (j : Agent) (j0 : j ≠ 0) (accept : Accepts v 0 Z j) :
    min (val (v 0) (Z 0)) (val (v 0) (Z j)) ≤ b := by
  obtain ⟨_,_,_,best⟩ := max
  fin_cases j
  · exact False.elim (j0 rfl)
  · exact best Z ⟨full,fair 0,accept,Or.inr (fair 2)⟩
  · let T := reorder Z flip12
    have a0 : Accepts v 0 T 0 := (accepts_reorder v 0 Z flip12 0).mpr (fair 0)
    have a1 : Accepts v 0 T 1 := (accepts_reorder v 0 Z flip12 1).mpr accept
    have a2 : Accepts v 1 T 2 := (accepts_reorder v 1 Z flip12 2).mpr (fair 1)
    exact best T ⟨full_reorder Z full flip12,a0,a1,Or.inl a2⟩

def AttainsQuote (v : Price) (i : Agent) (Z : Bills) (b : ℝ) : Prop :=
  ∃ j, j ≠ i ∧ Accepts v i Z j ∧ min (val (v i) (Z i)) (val (v i) (Z j)) = b

theorem floor_alt_attains (v : Price) {b : ℝ} (max : MaximalPotential v b)
    (Z : Bills) (full : Full Z) (fair : EFX v Z) (w : FloorAlternate v 0 Z b) :
    AttainsQuote v 0 Z b := by
  obtain ⟨j,j0,accept,own,alt⟩ := w
  exact ⟨j,j0,accept,le_antisymm (accepted_pair_le_maximum v max Z full fair j j0 accept)
    (le_min own alt)⟩

theorem attains_relabel_iff (v : Price) (i : Agent) (Z : Bills) (b : ℝ)
    (p : Equiv.Perm Agent) (pi : p 0 = i) :
    AttainsQuote (rowPrice p v) 0 (reorder Z p) b ↔ AttainsQuote v i Z b := by
  constructor
  · rintro ⟨j,j0,a,h⟩
    refine ⟨p j,?_,?_,?_⟩
    · exact pi ▸ p.injective.ne j0
    · simpa only [Accepts,rowPrice,pi] using (accepts_reorder (rowPrice p v) 0 Z p j).mp a
    · simpa only [rowPrice,reorder,pi] using h
  · rintro ⟨j,j0,a,h⟩
    refine ⟨p.symm j,?_,?_,?_⟩
    · intro bad
      exact j0 (by rw [←pi,←bad,Equiv.apply_symm_apply])
    · apply (accepts_reorder (rowPrice p v) 0 Z p (p.symm j)).mpr
      simpa only [Accepts,rowPrice,pi,Equiv.apply_symm_apply] using a
    · simpa only [rowPrice,reorder,pi,Equiv.apply_symm_apply] using h

theorem ExhaustivePair.attaining_at_row {v : Price} {X Y : Bills}
    (hp : Positive v) (gen : ∀ i, DistinctRow (v i))
    (c : ExhaustivePair v X Y) (i : Agent) (move : X i ≠ Y i) :
    ∃ b, MaximalPotential (rowPrice (Equiv.swap 0 i) v) b ∧
      (AttainsQuote v i X b ∨ AttainsQuote v i Y b) := by
  let p := Equiv.swap 0 i
  have pi : p 0 = i := Equiv.swap_apply_left _ _
  have cs := c.relabel p
  have moved : reorder X p 0 ≠ reorder Y p 0 := by simpa [reorder, pi] using move
  have gp : DistinctRow (rowPrice p v 0) := gen (p 0)
  obtain ⟨b,max,quoted⟩ := cs.exists_maximum_quote (fun j => hp (p j)) gp moved
  refine ⟨b,max,?_⟩
  rcases quoted with ax | ay
  · exact Or.inl ((attains_relabel_iff v i X b p pi).mp
      (floor_alt_attains _ max _ cs.fullX cs.fairX ax))
  · exact Or.inr ((attains_relabel_iff v i Y b p pi).mp
      (floor_alt_attains _ max _ cs.fullY cs.fairY ay))

end AllocationTheory.BareSpecial

namespace AllocationTheory.BareSpecial
open AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "Gg" => Fin (k+3)
local notation "Pay" => Agent → Gg → ℝ
local notation "Stock" => Agent → Finset Gg

private theorem full_swap01 (P Q E : Finset Gg) (f : Full (![P,Q,E] : Stock)) :
    Full (![Q,P,E] : Stock) := by
  let s : Equiv.Perm Agent := Equiv.swap 0 1
  have eq : reorder (![P,Q,E] : Stock) s = ![Q,P,E] := by
    funext i; fin_cases i <;> simp [s,reorder,Equiv.swap_apply_def]
  rw [←eq];exact full_reorder _ f s

theorem strict_potential_cap (v : Pay) (hp : Positive v) {b : ℝ}
    (M : MaximalPotential v b) (P Q E : Finset Gg)
    (f : Full (![P,Q,E] : Stock)) (i : Agent) (io : i=1 ∨ i=2)
    (ac : Accepts v i ![P,Q,E] 2) :
    val (v 0) P ≤ b ∨ val (v 0) Q ≤ b := by
  by_contra! no
  obtain ⟨_,_,_,maximal⟩ := M
  have shut : ¬∃ Y, Admissible v Y ∧ b<potential v Y := by
    rintro ⟨Y,fy,up⟩; exact (not_lt_of_ge (maximal Y fy)) up
  rcases lt_trichotomy (val (v 0) P) (val (v 0) Q) with lt|eq|gt
  · have sw : Accepts v i ![Q,P,E] 2 := by
      intro j g hg
      fin_cases j
      · exact ac 1 g hg
      · exact ac 0 g hg
      · exact ac 2 g hg
    exact shut (trim_expensive_piece v hp Q P E (full_swap01 _ _ _ f) i io sw b no.1 lt)
  · have pq : ∀ g ∈ Q, val (v 0) (Q.erase g) ≤ val (v 0) P :=
      fun g hg => (val_erase_le _ (fun a => (hp 0 a).le) _ _ hg).trans eq.ge
    have qp : ∀ g ∈ P, val (v 0) (P.erase g) ≤ val (v 0) Q :=
      fun g hg => (val_erase_le _ (fun a => (hp 0 a).le) _ _ hg).trans eq.le
    exact shut (repair_above v hp P Q E f b no.1 no.2 pq qp
      (by rcases io with rfl|rfl;exact Or.inl ac;exact Or.inr ac))
  · exact shut (trim_expensive_piece v hp P Q E f i io ac b no.2 gt)

theorem full_at_fresh_seat (v : Pay) (hp : Positive v) {b : ℝ} (M : MaximalPotential v b)
    (T A B : Finset Gg) (fresh : b < val (v 0) T)
    (atT : Disjoint A T) (btT : Disjoint B T) (ab : Disjoint A B)
    (na : A.Nonempty) (nb : B.Nonempty)
    (aR : TwoRow.Pays (v 1) A T) (bR : TwoRow.Pays (v 2) B T)
    (aB : TwoRow.Pays (v 1) A B) (bA : TwoRow.Pays (v 2) B A) :
    ∃ Y : Stock, Full Y ∧ EFX v Y ∧ Y 0=T := by
  classical
  let D : Finset Gg := univ\T
  have asub : A ⊆ D := by simpa [D,Finset.subset_sdiff] using And.intro (subset_univ A) atT
  have bsub : B ⊆ D := by simpa [D,Finset.subset_sdiff] using And.intro (subset_univ B) btT
  obtain ⟨P,ps,_,_,aboveA,aboveB,pq,qp⟩ :=
    TwoRow.complete (v 1) (v 2) (fun g=>(hp 1 g).le) (fun g=>(hp 2 g).le) D A B asub bsub ab na nb aB bA
  let Q := D\P
  have tp : Disjoint T P := disjoint_left.mpr (fun g ht h => (mem_sdiff.mp (ps h)).2 ht)
  have tq : Disjoint T Q := disjoint_left.mpr (fun g ht h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 ht)
  have dpq : Disjoint P Q := disjoint_left.mpr (fun _ h g => (mem_sdiff.mp g).2 h)
  have cover (g : Gg) : g ∈ T ∨ g ∈ P ∨ g ∈ Q := by
    by_cases ht : g ∈ T
    · exact Or.inl ht
    by_cases h : g ∈ P
    · exact Or.inr (Or.inl h)
    exact Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,ht⟩,h⟩))
  have f := full_three T P Q tp tq dpq cover
  have pR : Accepts v 1 ![T,P,Q] 1 := by
    intro j g hg;fin_cases j
    · exact (aR g hg).trans aboveA
    · exact val_erase_le _ (fun g=>(hp 1 g).le) _ _ hg
    · exact pq g hg
  have qR : Accepts v 2 ![T,P,Q] 2 := by
    intro j g hg;fin_cases j
    · exact (bR g hg).trans aboveB
    · exact qp g hg
    · exact val_erase_le _ (fun g=>(hp 2 g).le) _ _ hg
  have cP := (strict_potential_cap v hp M T P Q f 2 (Or.inr rfl) qR).resolve_left (not_le_of_gt fresh)
  have ff := full_three T Q P tq tp dpq.symm (fun g => by rcases cover g with h|h|h;exact Or.inl h;exact Or.inr (Or.inr h);exact Or.inr (Or.inl h))
  have pR' : Accepts v 1 ![T,Q,P] 2 := by
    intro j g hg;fin_cases j
    · exact pR 0 g hg
    · exact pR 2 g hg
    · exact pR 1 g hg
  have cQ := (strict_potential_cap v hp M T Q P ff 1 (Or.inl rfl) pR').resolve_left (not_le_of_gt fresh)
  have first : Accepts v 0 ![T,P,Q] 0 := by
    apply favorite_accepts _ (fun i g=>(hp i g).le)
    intro j;fin_cases j
    · exact le_rfl
    · exact cP.trans fresh.le
    · exact cQ.trans fresh.le
  refine ⟨![T,P,Q],f,?_,rfl⟩
  intro i;fin_cases i
  · exact first
  · exact pR
  · exact qR

end AllocationTheory.BareSpecial

namespace AllocationTheory.BareSpecial
open AllocationTheory.AllInventory
open Finset
open AllocationTheory.TwoRow (Pays)
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => Agent → G → ℝ
local notation "Stock" => Agent → Finset G

def Catalogue (v : Price) (X Y : Stock) : Prop := ∀ Z, Full Z → EFX v Z → Z=X ∨ Z=Y

theorem catalogue_names (v : Price) (X Y : Stock) (only : Catalogue v X Y) (p : Equiv.Perm Agent) :
    Catalogue (rowPrice p v) (reorder X p) (reorder Y p) := by
  intro Z fz ez
  have undo (A : Stock) (h : reorder Z p.symm=A) : Z=reorder A p := by
    funext j
    simpa [reorder] using congrFun h (p j)
  exact (only _ (full_reorder Z fz p.symm) (fair_back v p ez)).imp (undo X) (undo Y)

theorem partial_target_bound (v : Price) (pos : Positive v) {b : ℝ} (mx : MaximalPotential v b)
    (X Y : Stock) (only : Catalogue v X Y) (F P Q : Finset G)
    (freshX : F≠X 0) (freshY : F≠Y 0) (fp : Disjoint P F) (fq : Disjoint Q F)
    (pq : Disjoint P Q) (np : P.Nonempty) (nq : Q.Nonempty)
    (pf : Pays (v 1) P F) (qf : Pays (v 2) Q F) (pw : Pays (v 1) P Q)
    (qw : Pays (v 2) Q P) : val (v 0) F≤b := by
  by_contra! h
  obtain ⟨Z,fz,ez,zf⟩ := full_at_fresh_seat v pos mx F P Q h fp fq pq np nq pf qf pw qw
  rcases only Z fz ez with rfl|rfl
  · exact freshX zf.symm
  · exact freshY zf.symm

theorem singleton_bound (v : Price) (pos : Positive v) {b : ℝ} (mx : MaximalPotential v b)
    (X Y : Stock) (only : Catalogue v X Y) (g x y : G) (xg : x≠g) (yg : y≠g) (xy : x≠y)
    (freshX : {g}≠X 0) (freshY : {g}≠Y 0) : v 0 g≤b := by
  have all (i : Agent) (a c : G) : Pays (v i) {a} {c} := by
    intro z mz
    have := mem_singleton.mp mz; subst z
    simpa [AllocationTheory.TwoRow.cash] using (pos i a).le
  have ub := partial_target_bound v pos mx X Y only {g} {x} {y} freshX freshY
    (by simpa using xg) (by simpa using yg) (by simpa using xy)
    (singleton_nonempty _) (singleton_nonempty _) (all 1 _ _) (all 2 _ _) (all 1 _ _) (all 2 _ _)
  simpa [AllInventory.val] using ub

end AllocationTheory.BareSpecial

namespace AllocationTheory.Singletons
open Finset ValuationTools.FiniteRepricing
open AllocationTheory.AllInventory (Agent val Accepts reorder)
variable {n:Nat}
local notation "A" => Agent
local notation "G" => Fin (n+4)
local notation "Market" => (A→G→ℝ)
local notation "Owner" => (G→A)
local notation "Pk" => (A→Finset G)
set_option maxHeartbeats 0

theorem three_count_of_three {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {v : I → J → ℝ} {X Y Z : J → I} (xy : X ≠ Y) (xz : X ≠ Z) (yz : Y ≠ Z)
    (fx : Fair v X) (fy : Fair v Y) (fz : Fair v Z) : 3 ≤ count v := by
  classical
  have sub : ({X, Y, Z} : Finset (J → I)) ⊆ fairMaps v := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    exact Finset.mem_filter.mpr ⟨mem_univ _,hw.elim (fun eq => eq ▸ fx) (fun alt => alt.elim (fun eq => eq ▸ fy) (fun eq => eq ▸ fz))⟩
  simpa [count,xy,xz,yz] using Finset.card_le_card sub

structure Pair (v : Market) where
  X : Owner
  Y : Owner
  ne : X≠Y
  positive : Positive v
  generic : Generic v
  oldX : Fair v X
  oldY : Fair v Y
  only : ∀ Z : Owner,Fair v Z → Z=X ∨ Z=Y

theorem Pair.small {v : Market} (p : Pair v) : count v<3 := by
  classical
  have sub : fairMaps v⊆{p.X,p.Y} := by
    intro Z hz;simpa only [mem_insert,mem_singleton] using p.only Z (mem_filter.mp hz).2
  have cap := Finset.card_le_card sub
  have e : ({p.X,p.Y}:Finset Owner).card=2 := Finset.card_pair p.ne
  change (fairMaps v).card<3
  omega

theorem only_of_small {v : Market} {X Y : Owner} (ne : X≠Y) (x : Fair v X)
    (y : Fair v Y) (small : count v<3) : ∀ Z,Fair v Z → Z=X ∨ Z=Y := by
  intro Z z;by_contra! bad
  exact (not_le_of_gt small) (three_count_of_three ne bad.1.symm bad.2.symm x y z)

theorem packet_full (X : Owner) : AllInventory.Full (packet X) := by
  refine ⟨fun _=>subset_univ _,?_⟩
  intro g _;exact ⟨X g,mem_filter.mpr ⟨mem_univ _,rfl⟩,fun i h=>(mem_filter.mp h).2.symm⟩

theorem packet_efx {v : Market} {X : Owner} (nn : Nonnegative v) (ok : Fair v X) :
    AllInventory.EFX v (packet X) := by
  intro i j g hg
  by_cases ij:i=j
  · subst j;exact AllInventory.val_erase_le _ (nn i) g _ hg
  · exact ok i j ij g hg

theorem packet_inj : Function.Injective (fun X:Owner=>packet X) := by
  intro X Y eq;change packet X=packet Y at eq;funext g
  have m : g∈packet X (X g) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  rw [congrFun eq (X g)] at m
  exact (mem_filter.mp m).2.symm

theorem Pair.only_packets {v:Market} (p:Pair v) (Z:A→Finset G)
    (fz : AllInventory.Full Z) (ez : AllInventory.EFX v Z) :
    Z=packet p.X ∨ Z=packet p.Y := by
  let W := AllInventory.physicalOwner Z fz
  have pe : packet W=Z := funext (AllInventory.physical_packet Z fz)
  have h := p.only W (AllInventory.physical_fair v Z fz ez)
  exact h.imp (fun e=>pe.symm.trans (congrArg (fun w:Owner=>packet w) e))
    (fun e=>pe.symm.trans (congrArg (fun w:Owner=>packet w) e))

theorem fair_surjective {v:Market} (pos:Positive v) {X:Owner} (old:Fair v X) : Function.Surjective X := by
  intro i
  obtain ⟨g,gg⟩:=AllInventory.nonempty_receipts v pos (packet X) (packet_full X)
    (packet_efx (fun a z=>(pos a z).le) old) i
  exact ⟨g,(mem_filter.mp gg).2⟩
theorem Pair.surjX {v:Market} (p:Pair v) :Function.Surjective p.X := fair_surjective p.positive p.oldX
theorem Pair.surjY {v:Market} (p:Pair v) :Function.Surjective p.Y := fair_surjective p.positive p.oldY
def Pair.flip {v:Market} (p:Pair v) : Pair v :=
  ⟨p.Y,p.X,p.ne.symm,p.positive,p.generic,p.oldY,p.oldX,fun z f=>(p.only z f).symm⟩
def Same {v:Market} (p:Pair v):Prop:=∃ r:Equiv.Perm A,∀i,packet p.X i=packet p.Y (r i)
def width (X:Owner) (i:A) := (packet X i).card
theorem width_sum (X:Owner):∑i:A,width X i=n+4:=by
  simpa [width,packet] using
    (Finset.sum_card_fiberwise_eq_card_filter (Finset.univ:Finset G) (Finset.univ:Finset A) X)
theorem two_bare {v : Market} {X : Owner} (nn : Nonnegative v) (old : Fair v X)
    {i j : A} (ij : i ≠ j) (one : width X i = 1) (two : width X j = 1) : 3 ≤ count v := by
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp one
  obtain ⟨c,hc⟩ := Finset.card_eq_one.mp two
  obtain ⟨k,ki,kj⟩ := (by decide : ∀ i j : A, ∃ k : A, k ≠ i ∧ k ≠ j) i j
  have wide : 2 ≤ width X k := by
    have sum := width_sum X
    rw [Fin.sum_univ_three] at sum
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> omega
  obtain ⟨U,W,Z,uw,uz,wz,fu,fw,fz⟩ := ValuationTools.TwoHouse.three_of_any_two_houses
    v nn X old ki kj ij b c hb hc wide
  exact three_count_of_three uw uz wz fu fw fz

theorem others_wide {v : Market} (p : Pair v) {X : Owner} (old : Fair v X)
    {i : A} (one : width X i = 1) {j : A} (ji : j ≠ i) : 2 ≤ width X j := by
  have notOne : width X j ≠ 1 := fun h =>
    (not_le_of_gt p.small) (two_bare (fun i g => (p.positive i g).le) old ji h one)
  obtain ⟨g,gg⟩ := fair_surjective p.positive old j
  have pos : 0 < width X j := Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨mem_univ _,gg⟩⟩
  omega

theorem bare_favourite {v : Market} (p : Pair v) {X : Owner} (old : Fair v X)
    {i : A} {h : G} (one : packet X i = {h}) (g : G) (gh : g ≠ h) : v i g < v i h := by
  have hw : width X i = 1 := by simp [width,one]
  have gm : g ∈ packet X (X g) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have gi : X g ≠ i := by
    intro eq; rw [eq,one] at gm; exact gh (mem_singleton.mp gm)
  have size : 2 ≤ (packet X (X g)).card := others_wide p old hw gi
  obtain ⟨t,tm,tg⟩ : ∃ t∈packet X (X g), t≠g := by
    by_contra! no
    have small : packet X (X g) ⊆ {g} := fun a ha => mem_singleton.mpr (no _ ha)
    have cap := card_le_card small
    simp only [card_singleton] at cap
    exact (by omega : False)
  have m : g ∈ (packet X (X g)).erase t := mem_erase.mpr ⟨tg.symm,gm⟩
  have bound := old i (X g) gi.symm t tm
  have low : v i g ≤ payment v i ((packet X (X g)).erase t) :=
    Finset.single_le_sum (fun z _ => (p.positive i z).le) m
  have le : v i g ≤ v i h := by simpa [one,payment,ValuationTools.TwoCuts.val] using low.trans bound
  apply lt_of_le_of_ne le
  intro eq;apply gh
  have fe : payment v i {g} = payment v i {h} := by simpa [payment,ValuationTools.TwoCuts.val] using eq
  simpa using p.generic i fe

theorem same_label_if_twice_bare {v : Market} (p : Pair v) {i : A} {g h : G}
    (x : packet p.X i = {g}) (y : packet p.Y i = {h}) : g = h := by
  by_contra ne
  exact (lt_asymm (bare_favourite p p.oldX x h (Ne.symm ne)) (bare_favourite p p.oldY y g ne))

end AllocationTheory.Singletons

namespace AllocationTheory.Singletons
open Finset ValuationTools.FiniteRepricing
open AllocationTheory.AllInventory (Agent val Accepts reorder)
variable {n:Nat}
local notation "A" => Agent
local notation "G" => Fin (n+4)
local notation "Market" => (A→G→ℝ)
local notation "Owner" => (G→A)
local notation "Pk" => (A→Finset G)
set_option maxHeartbeats 0

def send (X : Owner) (b : A) (x : G) : Owner := fun g => if g=x then b else X g

private theorem mem_packet (X : Owner) (g : G) (i : A) : g ∈ packet X i ↔ X g=i :=
  ⟨fun h => (mem_filter.mp h).2,fun e => mem_filter.mpr ⟨mem_univ _,e⟩⟩
theorem packet_send_from (X : Owner) (b : A) (x : G) (diff : X x ≠ b) :
    packet (send X b x) (X x) = (packet X (X x)).erase x := by
  ext g;simp only [mem_packet,mem_erase]
  by_cases gx : g=x <;> simp [send,gx,Ne.symm diff]
theorem packet_send_to (X : Owner) (b : A) (x : G) (diff : X x ≠ b) :
    packet (send X b x) b = insert x (packet X b) := by
  ext g;simp only [mem_packet,mem_insert]
  by_cases gx : g=x <;> simp [send,gx]
theorem packet_send_unmoved (X : Owner) (b : A) (x : G) {j : A} (jx : j≠X x) (jb : j≠b) :
    packet (send X b x) j=packet X j := by
  ext g;simp only [mem_packet]
  by_cases gx : g=x <;> simp [send,gx,Ne.symm jb,Ne.symm jx]

theorem valid_gift_of_heads {v : Market} {X : Owner} (nn : Nonnegative v) (old : Fair v X)
    {a b : A} (ab : a ≠ b) {h x : G} (bare : packet X b={h}) (xa : X x=a)
    (wide : 2 ≤ width X a) (covers : ∀ i, v i h ≤ val (v i) (packet X i))
    (maxHead : ∀ z∈packet X a, val (v a) ((packet X a).erase z) ≤ val (v a) ((packet X a).erase x))
    (housePay : v a h ≤ val (v a) ((packet X a).erase x))
    (headPay : ∀ j, j≠a → ∀ g∈packet X j, val (v a) ((packet X j).erase g) ≤ val (v a) ((packet X a).erase x)) :
    Fair v (send X b x) := by
  let Z := send X b x
  have ab' : X x≠b := xa ▸ ab
  have donated : packet Z a = (packet X a).erase x := xa ▸ packet_send_from X b x ab'
  have to' : packet Z b = {x,h} := by rw [packet_send_to X b x ab',bare]
  have stay (j : A) (ja : j≠a) (jb : j≠b) : packet Z j=packet X j :=
    packet_send_unmoved X b x (xa ▸ ja) jb
  have xmem : x∈packet X a := mem_filter.mpr ⟨mem_univ _,xa⟩
  have hown : X h=b := (mem_filter.mp (show h∈packet X b from bare ▸ mem_singleton_self _)).2
  have xh : x≠h := fun e => ab (xa.symm.trans ((congrArg X e).trans hown))
  have before := packet_efx nn old
  have inc (i : A) (ia : i≠a) : val (v i) (packet X i) ≤ val (v i) (packet Z i) := by
    by_cases ib : i=b
    · subst i;apply AllInventory.val_mono _ (nn _)
      rw [bare,to'];exact subset_insert _ _
    · rw [stay i ia ib]
  obtain ⟨t,tm⟩ : ((packet X a).erase x).Nonempty := by
    apply Finset.card_pos.mp;rw [card_erase_of_mem xmem];change 2≤(packet X a).card at wide;omega
  have xt : x≠t := Ne.symm (mem_erase.mp tm).1
  have xfloor (i : A) : v i x≤val (v i) ((packet X a).erase t) :=
    Finset.single_le_sum (fun y _ => nn i y) (mem_erase.mpr ⟨xt,xmem⟩)
  have payx (i : A) : v i x≤val (v i) (packet Z i) := by
    by_cases ia : i=a
    · subst i;rw [donated];exact (xfloor a).trans (maxHead t (mem_erase.mp tm).2)
    · exact (xfloor i).trans ((before i a t (mem_erase.mp tm).2).trans (inc i ia))
  have payh (i : A) : v i h≤val (v i) (packet Z i) := by
    by_cases ia : i=a
    · subst i;rw [donated];exact housePay
    · exact (covers i).trans (inc i ia)
  intro i j ij g gm
  change val (v i) ((packet Z j).erase g)≤val (v i) (packet Z i)
  change g∈packet Z j at gm
  by_cases jb : j=b
  · subst j;rw [to'] at gm ⊢
    rcases (by simpa using gm : g=x ∨ g=h) with rfl|rfl
    · simpa [xh,Ne.symm xh,AllInventory.val] using payh i
    · simpa [xh,Ne.symm xh,AllInventory.val] using payx i
  by_cases ia : i=a
  · subst i;rw [donated,stay j (Ne.symm ij) jb]
    exact headPay j (Ne.symm ij) g ((stay j (Ne.symm ij) jb) ▸ gm)
  by_cases ja : j=a
  · subst j;rw [donated] at gm ⊢
    exact (AllInventory.val_mono _ (nn _) (erase_subset_erase g (erase_subset x _))).trans
      ((before i a g (mem_erase.mp gm).2).trans (inc i ia))
  · rw [stay j ja jb] at gm ⊢;exact (before i j g gm).trans (inc i ia)

theorem valid_gift {v : Market} {X : Owner} (nn : Nonnegative v) (old : Fair v X)
    {a b : A} (ab : a ≠ b) {h x : G} (bare : packet X b={h}) (xa : X x=a)
    (wide : 2 ≤ width X a) (covers : ∀ i, v i h ≤ val (v i) (packet X i))
    (maxHead : ∀ z∈packet X a, val (v a) ((packet X a).erase z) ≤ val (v a) ((packet X a).erase x))
    (rich : ∀ j, j≠a → val (v a) (packet X j) ≤ val (v a) ((packet X a).erase x)) :
    Fair v (send X b x) := by
  apply valid_gift_of_heads nn old ab bare xa wide covers maxHead
  · simpa [bare,AllInventory.val] using rich b (Ne.symm ab)
  · intro j ja g gm
    exact (AllInventory.val_erase_le _ (nn _) _ _ gm).trans (rich j ja)

theorem bare_alternate {v : Market} {X : Owner} (nn : Nonnegative v) {b : A} {h : G}
    (bare : packet X b={h}) : ∃ j, j≠b ∧ AllInventory.Accepts v b (packet X) j := by
  obtain ⟨z,zb⟩ := exists_ne b
  obtain ⟨j,jm,hi⟩ := exists_max_image ((univ : Finset A).erase b)
    (fun q => val (v b) (packet X q)) ⟨z,mem_erase.mpr ⟨zb,mem_univ _⟩⟩
  refine ⟨j,(mem_erase.mp jm).1,?_⟩
  intro q g gm
  by_cases qb : q=b
  · subst q;rw [bare] at gm ⊢;obtain rfl:=mem_singleton.mp gm
    simpa [AllInventory.val] using AllInventory.val_nonneg (v b) (nn b) (packet X j)
  · exact (AllInventory.val_erase_le _ (nn _) _ _ gm).trans (hi q (mem_erase.mpr ⟨qb,mem_univ _⟩))

def Rigid (v : Market) (P : Pk) (i : A) := ∀ j, j≠i → ¬ Accepts v i P j
private theorem chooseCycle :
    ∀ f : A→A, (∀ i, f i≠i) → ∃ q : A→A,
      Function.Bijective q ∧ (∃ i,q i≠i) ∧ ∀ i,q i=i ∨ q i=f i := by decide

theorem no_same_reorder {v : Market} {p : Pair v} (no : ¬ Same p) (e : Equiv.Perm A) :
    reorder (packet p.X) e ≠ packet p.Y := by
  intro eq;apply no;refine ⟨e.symm,?_⟩
  intro i;simpa [reorder] using congrFun eq (e.symm i)

private theorem separate {X : Owner} (sur : Function.Surjective X) :
    Function.Injective (packet X) := by
  intro i j eq;obtain ⟨g,hg⟩:=sur i
  have mi : g∈packet X i := mem_filter.mpr ⟨mem_univ _,hg⟩
  exact hg.symm.trans (mem_filter.mp (eq ▸ mi : g∈packet X j)).2

theorem rigid_on_old {v : Market} (p : Pair v) (no : ¬ Same p) :
    ∃ i, Rigid v (packet p.X) i := by
  classical
  by_contra! h
  have chooseAlt (i:A) : ∃ j, j≠i ∧ Accepts v i (packet p.X) j := by
    have H:=h i;unfold Rigid at H;push_neg at H;exact H
  choose f moved paid using chooseAlt
  obtain ⟨q,bij,⟨t,tmove⟩,qs⟩ := chooseCycle f moved
  let e := Equiv.ofBijective q bij
  have ex := packet_efx (fun i g=>(p.positive i g).le) p.oldX
  have ready (i:A) : Accepts v i (packet p.X) (e i) := by
    change Accepts v i (packet p.X) (q i)
    rcases qs i with eq|eq
    · rw [eq];exact ex i
    · rw [eq];exact paid i
  rcases p.only_packets _ (AllInventory.full_reorder _ (packet_full p.X) e)
      (AllInventory.fair_reordered v _ e ready) with same|same
  · exact tmove (separate p.surjX (congrFun same t))
  · exact no_same_reorder no e same

theorem rigid_peak {v : Market} (nn : Nonnegative v) (P : Pk) (i : A) (sink : Rigid v P i) :
    ∃ x ∈ P i, (∀ g∈P i, val (v i) ((P i).erase g) ≤ val (v i) ((P i).erase x)) ∧
       ∀ k, k≠i → val (v i) (P k) < val (v i) ((P i).erase x) := by
  classical
  obtain ⟨z,zi⟩ := exists_ne i
  obtain ⟨j,jm,hi⟩ := exists_max_image ((univ:Finset A).erase i)
    (fun q=>val (v i) (P q)) ⟨z,mem_erase.mpr ⟨zi,mem_univ _⟩⟩
  have fail:=sink j (mem_erase.mp jm).1
  unfold Accepts at fail;push_neg at fail
  obtain ⟨k,g,gm,gt⟩:=fail
  have ki : k=i := by
    by_contra nz
    exact (not_le_of_gt gt) ((AllInventory.val_erase_le _ (nn _) _ _ gm).trans
      (hi _ (mem_erase.mpr ⟨nz,mem_univ _⟩)))
  subst k
  obtain ⟨x,xm,peak⟩:=exists_max_image (P i) (fun z=>val (v i) ((P i).erase z)) ⟨g,gm⟩
  exact ⟨x,xm,peak,fun k n => ((hi _ (mem_erase.mpr ⟨n,mem_univ _⟩)).trans_lt gt).trans_le (peak g gm)⟩

theorem donation_forced {v : Market} (p : Pair v) (no : ¬ Same p) {b:A} {h:G}
    (bare : packet p.X b={h}) (cover : ∀ i,v i h ≤ val (v i) (packet p.X i)) :
    ∃ (a : A) (x : G), a≠b ∧ p.X x=a ∧ p.Y=send p.X b x ∧ Rigid v (packet p.X) a ∧
      (∀ k,k≠a → val (v a) (packet p.X k) < val (v a) ((packet p.X a).erase x)) := by
  have nn : Nonnegative v := fun i g => (p.positive i g).le
  obtain ⟨a,rig⟩:=rigid_on_old p no
  have ab : a≠b := by
    intro eq;subst a
    obtain ⟨j,ne,paid⟩:=bare_alternate nn bare
    exact rig j ne paid
  obtain ⟨x,xm,peak,rich⟩:=rigid_peak nn _ a rig
  have xa := (mem_filter.mp xm).2
  have sz : width p.X b = 1 := by simp [width,bare]
  have wide := others_wide p p.oldX sz ab
  have safe := valid_gift nn p.oldX ab bare xa wide cover peak (fun k nk=>(rich k nk).le)
  rcases p.only _ safe with eq|eq
  · have bad := congrFun eq x; simp [send,xa,Ne.symm ab] at bad
  · exact ⟨a,x,ab,xa,eq.symm,rig,rich⟩

theorem deficit_alternate {v : Market} (p : Pair v) {b d : A} {h : G}
    (bare : packet p.X b={h}) (debt : val (v d) (packet p.X d)<v d h) :
    Accepts v d (packet p.X) b := by
  intro j g hg
  have le := (packet_efx (fun i t=>(p.positive i t).le) p.oldX d j g hg).trans debt.le
  simpa [bare,AllInventory.val] using le

theorem flip_diff {v:Market} (p:Pair v) (no:¬ Same p) : ¬ Same p.flip := by
  rintro ⟨e,he⟩;apply no;refine ⟨e.symm,?_⟩;intro i
  simpa [Pair.flip] using (he (e.symm i)).symm

theorem must_be_poor {v:Market} (p:Pair v) (no:¬Same p) {b:A} {h:G}
    (bare:packet p.X b={h}) (fixed:packet p.Y b={h}) :
    ∃ d,d≠b ∧ val (v d) (packet p.X d)<v d h := by
  by_contra! none
  have cover (i:A) : v i h≤val (v i) (packet p.X i) := by
    by_cases ib:i=b
    · subst i;simp [bare,AllInventory.val]
    · exact none i ib
  obtain ⟨a,x,ab,xa,Y,_,_⟩:=donation_forced p no bare cover
  have xb : p.X x≠b := xa ▸ ab
  have xh : x≠h := by
    intro eq;apply xb;rw [eq];exact (mem_packet _ _ _).mp (bare ▸ mem_singleton_self _)
  have mem : x∈packet p.Y b := by rw [Y,packet_send_to p.X b x xb];exact mem_insert_self _ _
  exact xh (mem_singleton.mp (fixed ▸ mem))

end AllocationTheory.Singletons

namespace AllocationTheory.Singletons
open Finset ValuationTools.FiniteRepricing
open AllocationTheory.AllInventory (Agent val Accepts reorder)
variable {n:Nat}
local notation "A" => Agent
local notation "G" => Fin (n+4)
local notation "Market" => (A→G→ℝ)
local notation "Owner" => (G→A)
local notation "Pk" => (A→Finset G)
set_option maxHeartbeats 0

private theorem inP (X : Owner) (g : G) (a : A) : g∈packet X a ↔ X g=a :=
  ⟨fun h=>(mem_filter.mp h).2,fun e=>mem_filter.mpr ⟨mem_univ _,e⟩⟩
private theorem trio : ∀ a b c : A, a≠b → a≠c → b≠c → ∀ j,j=a ∨ j=b ∨ j=c := by decide
private theorem coverMatch : ∀ a b k : A, a≠b → k≠b → ∃ q : A→A,
    Function.Bijective q ∧ q a=b ∧ q b=k := by decide

theorem deny_common_bare {v : Market} (p : Pair v) {h:G} {b:A}
    (bare : packet p.X b={h}) (fixed : packet p.Y b = packet p.X b)
    (openSeats : ∀ i, i≠b → ∀ j, j≠b → Accepts v i (packet p.X) j) :
    ∀ a, a≠b → ¬ Accepts v a (packet p.X) b := by
  intro a ab accept
  obtain ⟨k,kb,big⟩ := bare_alternate (fun i g=>(p.positive i g).le) bare
  obtain ⟨q,bij,qa,qb⟩:=coverMatch a b k ab kb
  let e:=Equiv.ofBijective q bij
  have ready (i:A) : Accepts v i (packet p.X) (e i) := by
    change Accepts v i (packet p.X) (q i)
    by_cases ia:i=a
    · subst i;simpa only [qa] using accept
    by_cases ib:i=b
    · subst i;simpa only [qb] using big
    · exact openSeats i ib _ (fun eq=>ia (bij.1 (eq.trans qa.symm)))
  have diff : packet p.X k≠packet p.X b := by
    intro eq;obtain ⟨g,gg⟩:=p.surjX k
    exact kb (gg.symm.trans ((inP _ _ _).mp (eq ▸ (inP _ _ _).mpr gg)))
  rcases p.only_packets _ (AllInventory.full_reorder _ (packet_full p.X) e)
      (AllInventory.fair_reordered v _ e ready) with same|same
  · apply diff;simpa [reorder,e,qb] using congrFun same b
  · apply diff;simpa [reorder,e,qb] using (congrFun same b).trans fixed

private theorem impossible_peak {v : Market} (p : Pair v) {T : Owner} (old : Fair v T)
    {a b : A} (ab : a≠b) {h x:G} (bare : packet T b={h})
    (fixedX : packet p.X b={h}) (fixedY : packet p.Y b={h}) (xa : T x=a)
    (cover : ∀ i, v i h ≤ val (v i) (packet T i))
    (above : v a h≤val (v a) ((packet T a).erase x))
    (peak : ∀ j g,g∈packet T j → val (v a) ((packet T j).erase g)≤val (v a) ((packet T a).erase x)) :
    False := by
  have wide := others_wide p old (show width T b=1 by simp [width,bare]) ab
  have ok := valid_gift_of_heads (fun i g=>(p.positive i g).le) old ab bare xa wide cover
    (peak a) above (fun j _=>peak j)
  have nx : x≠h := by
    have H : T h=b := (inP _ _ _).mp (bare ▸ mem_singleton_self _)
    intro eq;exact ab (xa.symm.trans ((congrArg T eq).trans H))
  have updated : x∈packet (send T b x) b := (inP _ _ _).mpr (by simp [send])
  rcases p.only _ ok with eq|eq
  · rw [eq,fixedX] at updated;exact nx (mem_singleton.mp updated)
  · rw [eq,fixedY] at updated;exact nx (mem_singleton.mp updated)

theorem fixed_bare_swap {v : Market} (p : Pair v) {b a d : A}
    (ba : b≠a) (bd : b≠d) (ad : a≠d) {h:G} (bare : packet p.X b={h})
    (swaps : ∀ j,packet p.Y j=packet p.X ((Equiv.swap a d) j)) : False := by
  classical
  let e:=Equiv.swap a d
  have board : packet p.Y = reorder (packet p.X) e := funext swaps
  have nn : Nonnegative v := fun i g=>(p.positive i g).le
  have fixed : packet p.Y b=packet p.X b := by simpa [Equiv.swap_apply_of_ne_of_ne ba bd] using swaps b
  have others : ∀ i,i≠b → ∀ j,j≠b → Accepts v i (packet p.X) j := by
    intro i ib j jb
    have y : Accepts v i (reorder (packet p.X) e) i := board ▸ (packet_efx nn p.oldY i)
    have y' := (AllInventory.accepts_reorder v i _ e i).mp y
    have xx : Accepts v i (packet p.X) i := packet_efx nn p.oldX i
    rcases trio b a d ba bd ad i with ib'|ia|id
    · exact (ib ib').elim
    · subst i;rcases trio b a d ba bd ad j with jb'|rfl|rfl
      · exact (jb jb').elim
      · exact xx
      · simpa [e] using y'
    · subst i;rcases trio b a d ba bd ad j with jb'|rfl|rfl
      · exact (jb jb').elim
      · simpa [e] using y'
      · exact xx
  have deny := deny_common_bare p bare fixed others
  have rich (i : A) (ib : i≠b) : ∃ j g,g∈packet p.X j ∧ v i h<val (v i) ((packet p.X j).erase g) := by
    have H := deny i ib;unfold Accepts at H;push_neg at H
    simpa [bare,AllInventory.val] using H
  have funded : ∀ i j,i≠b → j≠b → v i h≤val (v i) (packet p.X j) := by
    intro i j ib jb;obtain ⟨k,g,gm,gt⟩:=rich i ib
    exact gt.le.trans (others i ib j jb k g gm)
  have fundedX (i : A) : v i h≤val (v i) (packet p.X i) := by
    by_cases ib:i=b
    · subst i;simp [bare,AllInventory.val]
    · exact funded i i ib ib
  have fundedY (i : A) : v i h≤val (v i) (packet p.Y i) := by
    by_cases ib:i=b
    · subst i;rw [fixed,bare];simp [AllInventory.val]
    · rw [swaps];apply funded _ _ ib
      have eb : e b=b := Equiv.swap_apply_of_ne_of_ne ba bd
      exact fun he => ib (e.injective (he.trans eb.symm))
  let score := fun g:G =>val (v a) ((packet p.X (p.X g)).erase g)
  obtain ⟨x,_,maxi⟩:=exists_max_image (univ:Finset G) score univ_nonempty
  have pk (j:A) (g:G) (hg:g∈packet p.X j) : val (v a) ((packet p.X j).erase g)≤score x := by
    have U:=maxi g (mem_univ _);rw [show score g=val (v a) ((packet p.X j).erase g) by
      simp only [score,(inP _ _ _).mp hg]] at U;exact U
  have high : v a h<score x := by
    obtain ⟨j,g,gm,gt⟩:=rich a (Ne.symm ba);exact gt.trans_le (pk j g gm)
  rcases trio b a d ba bd ad (p.X x) with xb|xa|xd
  · have xh : x=h := mem_singleton.mp (bare ▸ (inP _ _ _).mpr xb)
    have zero : score x=0 := by unfold score;rw [xb,bare,xh];simp [AllInventory.val]
    exact (not_lt_of_ge (nn a h)) (zero ▸ high)
  · have sx : score x=val (v a) ((packet p.X a).erase x) := by simp [score,xa]
    exact impossible_peak p p.oldX (Ne.symm ba) bare bare (fixed.trans bare) xa fundedX
      (sx ▸ high.le) (fun j g gm => sx ▸ pk j g gm)
  · have received : packet p.Y a=packet p.X d := by simpa using swaps a
    have yx : p.Y x=a := (inP _ _ _).mp (received.symm ▸ (inP _ _ _).mpr xd)
    have sy : score x=val (v a) ((packet p.Y a).erase x) := by simp [score,received,xd]
    apply impossible_peak p p.oldY (Ne.symm ba) (fixed.trans bare) bare (fixed.trans bare) yx fundedY (sy ▸ high.le)
    intro j g gm;rw [swaps] at gm ⊢;rw [←sy];exact pk _ _ gm

private theorem transposes : ∀ f:A→A,Function.Bijective f → ∀b,f b=b →
    (∃ i,f i≠i) → ∃ a d:A,b≠a ∧ b≠d ∧ a≠d ∧ ∀j,f j=Equiv.swap a d j := by decide
theorem frozen_if_same {v:Market} (p:Pair v) {b:A} {h:G} (x:packet p.X b={h}) (y:packet p.Y b={h})
    (same:Same p) : False := by
  obtain ⟨r,eq⟩:=same
  have inv (i:A) : packet p.Y i=packet p.X (r.symm i) := by simpa using (eq (r.symm i)).symm
  have fixed : r.symm b=b := (AllInventory.receipt_injective v p.positive (packet p.X) (packet_full p.X) (packet_efx (fun i g=>(p.positive i g).le) p.oldX)) ((inv b).symm.trans (y.trans x.symm))
  have nonid : ∃i,r.symm i≠i := by
    by_contra! h;apply p.ne;apply packet_inj;funext i;simpa [h i] using (inv i).symm
  obtain ⟨a,d,ba,bd,ad,form⟩:=transposes r.symm r.symm.bijective b fixed nonid
  exact fixed_bare_swap p ba bd ad x (fun j=>(inv j).trans (congrArg (packet p.X) (form j)))

end AllocationTheory.Singletons

namespace AllocationTheory.Singletons
open Finset ValuationTools.FiniteRepricing
open AllocationTheory.AllInventory (Agent val Accepts reorder)
variable {n:Nat}
local notation "A" => Agent
local notation "G" => Fin (n+4)
local notation "Market" => (A→G→ℝ)
local notation "Owner" => (G→A)
set_option maxHeartbeats 0

theorem Pair.exhaustive {v:Market} (p:Pair v) :
    BareSpecial.ExhaustivePair v (packet p.X) (packet p.Y) :=
  ⟨packet_full _,packet_efx (fun i g=>(p.positive i g).le) p.oldX,
   packet_full _,packet_efx (fun i g=>(p.positive i g).le) p.oldY,
   fun e=>p.ne (packet_inj e),p.only_packets⟩

theorem at_most_one_fixed {v:Market} (p:Pair v) {a b:A}
    (sa:packet p.X a=packet p.Y a) (sb:packet p.X b=packet p.Y b) : a=b := by
  by_contra ab;apply p.ne;funext g
  have tag (Z:Owner) (t:A):g∈packet Z t↔Z g=t := by simp [packet]
  have aa : (p.X g=a)↔(p.Y g=a):=by simp only [←tag,sa]
  have bb : (p.X g=b)↔(p.Y g=b):=by simp only [←tag,sb]
  have uniq:∀a b x y:A,a≠b→(x=a ↔ y=a)→(x=b ↔ y=b)→x=y:=by decide
  exact uniq _ _ _ _ ab aa bb

private theorem two_off (g:G) : ∃ x y:G, x≠g ∧ y≠g ∧ x≠y := by
  let a:G:=⟨0,by omega⟩
  let b:G:=⟨1,by omega⟩
  let c:G:=⟨2,by omega⟩
  have ab:a≠b:=fun e=>(by decide : (0:Nat)≠1) (congrArg Fin.val e)
  have ac:a≠c:=fun e=>(by decide : (0:Nat)≠2) (congrArg Fin.val e)
  have bc:b≠c:=fun e=>(by decide : (1:Nat)≠2) (congrArg Fin.val e)
  by_cases ga:a=g
  · exact ⟨b,c,fun e=>ab (ga.trans e.symm),fun e=>ac (ga.trans e.symm),bc⟩
  by_cases gb:b=g
  · exact ⟨a,c,ga,fun e=>bc (gb.trans e.symm),ac⟩
  exact ⟨a,b,ga,gb,ab⟩

theorem fresh_atom {v:Market} (p:Pair v) (i:A) (g:G) (β:ℝ)
    (floor:BareSpecial.MaximalPotential (AllInventory.rowPrice (Equiv.swap 0 i) v) β)
    (hx:{g}≠packet p.X i) (hy:{g}≠packet p.Y i) : v i g≤β := by
  let e:=Equiv.swap (0:A) i;have ei:e 0=i:=Equiv.swap_apply_left ..
  let u:=AllInventory.rowPrice e v
  obtain ⟨x,y,xg,yg,xy⟩:=two_off g
  have paid:=BareSpecial.singleton_bound u (fun a z=>p.positive (e a) z) floor
    (reorder (packet p.X) e) (reorder (packet p.Y) e)
    (BareSpecial.catalogue_names v _ _ p.only_packets e) g x y xg yg xy
    (by simpa only [reorder,ei] using hx) (by simpa only [reorder,ei] using hy)
  simpa only [u,AllInventory.rowPrice,ei] using paid

theorem fixed_bare_incompatible {v:Market} (p:Pair v) {b:A} {h:G}
    (old:packet p.X b={h}) (new:packet p.Y b={h}) : False := by
  by_cases same:Same p
  · exact frozen_if_same p old new same
  obtain ⟨d,db,debt⟩:=must_be_poor p same old new
  obtain ⟨a,ab,otherDebt⟩:=must_be_poor p.flip (flip_diff p same) new old
  change val (v a) (packet p.Y a)<v a h at otherDebt
  have fixed:=old.trans new.symm
  have shift:packet p.X d≠packet p.Y d:=fun e=>db (at_most_one_fixed p e fixed)
  obtain ⟨β,mx,won⟩:=p.exhaustive.attaining_at_row p.positive p.generic d shift
  have freshX:{h}≠packet p.X d:=by
    intro eq
    exact db ((AllInventory.receipt_injective v p.positive _ (packet_full p.X)
      (packet_efx (fun i g=>(p.positive i g).le) p.oldX)) (eq.symm.trans old.symm))
  have freshY:{h}≠packet p.Y d:=by
    intro eq
    exact db ((AllInventory.receipt_injective v p.positive _ (packet_full p.Y)
      (packet_efx (fun i g=>(p.positive i g).le) p.oldY)) (eq.symm.trans new.symm))
  have atom:=fresh_atom p d h β mx freshX freshY
  have later:BareSpecial.AttainsQuote v d (packet p.Y) β:=by
    rcases won with early|result
    · obtain ⟨j,_,_,lower⟩:=early
      exact (debt.not_ge (atom.trans (lower ▸ min_le_left _ _))).elim
    · exact result
  obtain ⟨j,jd,alt,up⟩:=later
  have da:d≠a:=by
    intro eq;subst a
    exact otherDebt.not_ge (atom.trans (up ▸ min_le_left _ _))
  have paidA:=deficit_alternate p.flip new otherDebt
  obtain ⟨t,tb,paidB⟩:=bare_alternate (fun i g=>(p.positive i g).le) new
  obtain ⟨r,no⟩:=rigid_on_old p.flip (flip_diff p same)
  change Rigid v (packet p.Y) r at no
  rcases (by decide : ∀a b d:A,a≠b→d≠b→d≠a→∀r:A,r=a ∨ r=b ∨ r=d) a b d ab db da r with e|e|e
  · subst r;exact no b (Ne.symm ab) paidA
  · subst r;exact no t tb paidB
  · subst r;exact no j jd alt

end AllocationTheory.Singletons

namespace AllocationTheory.Singletons
open Finset ValuationTools.FiniteRepricing
open AllocationTheory.AllInventory (Agent)
variable {n:Nat}
local notation "A" => Agent
local notation "G" => Fin (n+4)
local notation "Market" => (A→G→ℝ)
local notation "Owner" => (G→A)

theorem weak_three_of_bare_twice (v:Market) (nn:Nonnegative v) {X Y:Owner} (ne:X≠Y)
    (fx:Fair v X) (fy:Fair v Y) (i:A) (xb:(packet X i).card=1) (yb:(packet Y i).card=1) :
    3≤count v := by
  classical
  by_contra! small
  obtain ⟨u,pos,gen,ord⟩:=pricing v nn
  have two:=AllInventory.at_least_two_all_rungs (by omega : 3≤n+4) u (fun j g=>(pos j g).le)
  have eq:fairMaps u=fairMaps v:=eq_of_subset_of_card_le (inclusion v u ord) (show (fairMaps v).card≤(fairMaps u).card from (by omega : count v≤count u))
  have memEquiv (w:Market) (Z:Owner):Z∈fairMaps w↔Fair w Z:=by simp [fairMaps]
  have ux:Fair u X:=(memEquiv u X).mp (eq ▸ (memEquiv v X).mpr fx)
  have uy:Fair u Y:=(memEquiv u Y).mp (eq ▸ (memEquiv v Y).mpr fy)
  have only:∀Z,Fair u Z→Z=X ∨ Z=Y:=fun Z h=>only_of_small ne fx fy small Z ((memEquiv v Z).mp (eq.symm ▸ (memEquiv u Z).mpr h))
  let p:Pair u:=⟨X,Y,ne,pos,gen,ux,uy,only⟩
  obtain ⟨h,hx⟩:=card_eq_one.mp xb
  obtain ⟨g,gy⟩:=card_eq_one.mp yb
  have hg:=same_label_if_twice_bare p (i:=i) hx gy
  exact fixed_bare_incompatible p hx (hg.symm ▸ gy)

theorem three_at_three (v:A→A→ℝ) (nn:Nonnegative v) : 3≤count v := by
  have good (e:Equiv.Perm A) : Fair v (fun g=>e g) := by
    have single (j:A) : packet (fun g=>e g) j={e.symm j} := by
      ext g;simpa only [packet,mem_filter,mem_univ,true_and,mem_singleton] using
        (show e g=j ↔ g=e.symm j from ⟨fun h=>e.injective (h.trans (e.apply_symm_apply j).symm),
          fun h=>h ▸ e.apply_symm_apply j⟩)
    intro i j _ g gm
    rw [single] at gm
    obtain rfl:=mem_singleton.mp gm
    simp [single,payment,ValuationTools.TwoCuts.val,nn i _]
  exact three_count_of_three (X:=fun g:A=>g) (Y:=fun g:A=>Equiv.swap (0:A) 1 g)
    (Z:=fun g:A=>Equiv.swap (0:A) 2 g) (by decide) (by decide) (by decide)
    (good (Equiv.refl _)) (good (Equiv.swap 0 1)) (good (Equiv.swap 0 2))

theorem weak_all_inventories {m:Nat} (hm:3≤m) (v:A→Fin m→ℝ) (nn:Nonnegative v)
    {X Y:Fin m→A} (ne:X≠Y) (fx:Fair v X) (fy:Fair v Y) (i:A)
    (x:(packet X i).card=1) (y:(packet Y i).card=1) : 3≤count v := by
  by_cases eq:m=3
  · subst m;exact three_at_three v nn
  obtain ⟨k,rfl⟩ : ∃k,m=k+4 := ⟨m-4,by omega⟩
  exact weak_three_of_bare_twice v nn ne fx fy i x y

theorem fresh_all_inventories {m:Nat} (hm:3≤m) (v:A→Fin m→ℝ) (nn:Nonnegative v)
    {X Y:Fin m→A} (ne:X≠Y) (fx:Fair v X) (fy:Fair v Y) (i:A)
    (x:(packet X i).card=1) (y:(packet Y i).card=1) :
    ∃ Z:Fin m→A, Z≠X ∧ Z≠Y ∧ Fair v Z := by
  classical
  have lower:=weak_all_inventories hm v nn ne fx fy i x y
  by_contra no
  have incl:fairMaps v⊆{X,Y}:=by
    intro Z h
    by_cases zx:Z=X
    · exact mem_insert.mpr (Or.inl zx)
    by_cases zy:Z=Y
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr zy))
    exact (no ⟨Z,zx,zy,(mem_filter.mp h).2⟩).elim
  have cap:count v≤2:=by
    simpa only [count,card_pair ne] using card_le_card incl
  omega

end AllocationTheory.Singletons
