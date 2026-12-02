import MinimumMultiplicity.AllocationTheory.PotentialRestriction

namespace AllocationTheory.AllInventory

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

theorem attains_is_whole_price {v : Price} {i : Agent} {Z : Bills} {b : ℝ}
    (aw : AttainsQuote v i Z b) : ∃ j, val (v i) (Z j) = b := by
  obtain ⟨j,_,_,cmp⟩ := aw
  rcases le_total (val (v i) (Z i)) (val (v i) (Z j)) with l | r
  · exact ⟨i,by rwa [min_eq_left l] at cmp⟩
  · exact ⟨j,by rwa [min_eq_right r] at cmp⟩

theorem no_common_exclusive_quotation {v : Price} {X Y : Bills}
    (noc : NoCommonPackets X Y) (i : Agent) (gen : DistinctRow (v i)) (b : ℝ) :
    ¬ (AttainsQuote v i X b ∧ AttainsQuote v i Y b) := by
  rintro ⟨ax,ay⟩
  obtain ⟨j,x⟩ := attains_is_whole_price ax
  obtain ⟨t,y⟩ := attains_is_whole_price ay
  exact noc j t (gen (x.trans y.symm))

theorem no_common_old_receipt_permutation {v : Price} (hp : Positive v)
    {X Y : Bills} (c : ExhaustivePair v X Y) (noc : NoCommonPackets X Y)
    (p : Equiv.Perm Agent) (i : Agent) (ip : p i ≠ i)
    (a : ∀ j, Accepts v j X (p j)) : False := by
  rcases c.exhaust (reorder X p) (full_reorder X c.fullX p)
      (fair_reordered v X p a) with e | e
  · exact ip (receipt_injective v hp X c.fullX c.fairX (congrFun e i))
  · exact noc (p i) i (congrFun e i)

theorem no_common_reciprocal {v : Price} (hp : Positive v)
    {X Y : Bills} (c : ExhaustivePair v X Y) (noc : NoCommonPackets X Y)
    (i j : Agent) (ij : i ≠ j) (a : Accepts v i X j) (b : Accepts v j X i) : False := by
  classical
  have move : Equiv.swap i j i ≠ i := by
    rw [Equiv.swap_apply_left]
    exact ij.symm
  apply no_common_old_receipt_permutation hp c noc (Equiv.swap i j) i move
  intro u
  by_cases ui : u = i
  · subst u; rwa [Equiv.swap_apply_left]
  by_cases uj : u = j
  · subst u; rwa [Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne ui uj]
  exact c.fairX u

theorem no_common_three_flexible {v : Price} (hp : Positive v)
    {X Y : Bills} (c : ExhaustivePair v X Y) (noc : NoCommonPackets X Y)
    (f : ∀ i, ∃ j, j ≠ i ∧ Accepts v i X j) : False := by
  obtain ⟨i,ni,a⟩ := f 0
  obtain ⟨j,nj,b⟩ := f 1
  obtain ⟨t,nt,d⟩ := f 2
  have ri : i = 1 ∨ i = 2 := by fin_cases i <;> simp_all
  have rj : j = 0 ∨ j = 2 := by fin_cases j <;> simp_all
  have rt : t = 0 ∨ t = 1 := by fin_cases t <;> simp_all
  have c01 := no_common_reciprocal hp c noc 0 1 (by decide)
  have c02 := no_common_reciprocal hp c noc 0 2 (by decide)
  have c12 := no_common_reciprocal hp c noc 1 2 (by decide)
  rcases ri with rfl | rfl <;> rcases rj with rfl | rfl <;> rcases rt with rfl | rfl
  · exact c01 a b
  · exact c01 a b
  · exact no_common_old_receipt_permutation hp c noc
      (Equiv.ofBijective ![1,2,0] (by decide)) 0 (by decide)
      (by intro i; fin_cases i <;> assumption)
  · exact c12 b d
  · exact c02 a d
  · exact no_common_old_receipt_permutation hp c noc
      (Equiv.ofBijective ![2,0,1] (by decide)) 0 (by decide)
      (by intro i; fin_cases i <;> assumption)
  · exact c02 a d
  · exact c12 b d

theorem attains_flexible {v : Price} {i : Agent} {Z : Bills} {b : ℝ}
    (a : AttainsQuote v i Z b) : ∃ j, j ≠ i ∧ Accepts v i Z j := by
  obtain ⟨j,ij,paid,_⟩ := a
  exact ⟨j,ij,paid⟩

theorem no_common_quote_split {v : Price} (hp : Positive v)
    (gen : ∀ i, DistinctRow (v i))
    {X Y : Bills} (c : ExhaustivePair v X Y) (noc : NoCommonPackets X Y) :
    ∃ b : Agent → ℝ,
      (∀ i, MaximalPotential (rowPrice (Equiv.swap 0 i) v) (b i)) ∧
      (∀ i, AttainsQuote v i X (b i) ↔ ¬AttainsQuote v i Y (b i)) ∧
      (∃ i, AttainsQuote v i X (b i)) ∧ (∃ i, AttainsQuote v i Y (b i)) := by
  classical
  choose b mb alt using (fun i => c.attaining_at_row hp gen i (noc i i))
  have nx (i : Agent) := no_common_exclusive_quotation noc i (gen i) (b i)
  have nocs : NoCommonPackets Y X := fun i j h => noc j i h.symm
  refine ⟨b,mb,?_,?_,?_⟩
  · intro i
    exact ⟨fun ax ay => nx i ⟨ax,ay⟩,fun na => (alt i).resolve_right na⟩
  · by_contra! no
    apply no_common_three_flexible hp c.swap nocs
    intro i
    exact attains_flexible ((alt i).resolve_left (no i))
  · by_contra! no
    apply no_common_three_flexible hp c noc
    intro i
    exact attains_flexible ((alt i).resolve_right (no i))

end AllocationTheory.AllInventory
