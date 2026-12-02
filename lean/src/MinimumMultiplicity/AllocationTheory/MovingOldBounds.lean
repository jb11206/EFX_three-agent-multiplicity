import MinimumMultiplicity.AllocationTheory.MatchedMoving
import MinimumMultiplicity.AllocationTheory.FreshSeat

namespace AllocationTheory.AllInventory

open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

theorem bills_vector_cases (Z : Bills) : (![Z 0,Z 1,Z 2] : Bills) = Z := by
  funext i
  fin_cases i <;> rfl

theorem old_foreign_head_le_maximum (v : Price) (hp : Positive v)
    {b : ℝ} (max : MaximalPotential v b) (Z : Bills) (full : Full Z)
    (fair : EFX v Z) (j : Agent) (j0 : j ≠ 0) (g : G) (hg : g ∈ Z j) :
    val (v 0) ((Z j).erase g) ≤ b := by
  by_contra! hi
  have own := hi.trans_le (fair 0 j g hg)
  have rival := hi.trans_le (val_erase_le (v 0) (fun x => (hp 0 x).le) g (Z j) hg)
  fin_cases j
  · exact j0 rfl
  · have fv : Full (![Z 0,Z 1,Z 2] : Bills) := bills_vector_cases Z ▸ full
    have pay : Accepts v 2 ![Z 0,Z 1,Z 2] 2 := bills_vector_cases Z ▸ fair 2
    exact (strict_potential_cap v hp max (Z 0) (Z 1) (Z 2) fv 2 (Or.inr rfl) pay).elim
      (not_le_of_gt own) (not_le_of_gt rival)
  · let Q := reorder Z flip12
    have e : (![Z 0,Z 2,Z 1] : Bills) = Q := by funext i; fin_cases i <;> rfl
    have fv : Full (![Z 0,Z 2,Z 1] : Bills) := e ▸ full_reorder Z full flip12
    have pay : Accepts v 1 ![Z 0,Z 2,Z 1] 2 :=
      e ▸ (accepts_reorder v 1 Z flip12 2).mpr (fair 1)
    exact (strict_potential_cap v hp max (Z 0) (Z 2) (Z 1) fv 1 (Or.inl rfl) pay).elim
      (not_le_of_gt own) (not_le_of_gt rival)

theorem old_physical_peeling (v : Price) (hp : Positive v)
    {b : ℝ} (max : MaximalPotential v b) {X Y : Bills}
    (c : ExhaustivePair v X Y) (T : Finset G) (short : T ⊂ X 0)
    (high : b < val (v 0) T) : T = Y 0 := by
  have off1 : Disjoint (X 1) T :=
    (full_disjoint X c.fullX (i:=1) (j:=0) (by decide)).mono_right short.subset
  have off2 : Disjoint (X 2) T :=
    (full_disjoint X c.fullX (i:=2) (j:=0) (by decide)).mono_right short.subset
  have d : Disjoint (X 1) (X 2) := full_disjoint X c.fullX (i:=1) (j:=2) (by decide)
  have non1 := nonempty_receipts v hp X c.fullX c.fairX 1
  have non2 := nonempty_receipts v hp X c.fullX c.fairX 2
  have head1 : TwoRow.Pays (v 1) (X 1) T := by
    intro g hg
    exact (head_mono (v 1) (fun x => (hp 1 x).le) short.subset g).trans
      (c.fairX 1 0 g (short.subset hg))
  have head2 : TwoRow.Pays (v 2) (X 2) T := by
    intro g hg
    exact (head_mono (v 2) (fun x => (hp 2 x).le) short.subset g).trans
      (c.fairX 2 0 g (short.subset hg))
  obtain ⟨Z,full,fair,t⟩ := full_at_fresh_seat v hp max T (X 1) (X 2)
    high off1 off2 d non1 non2 head1 head2 (c.fairX 1 2) (c.fairX 2 1)
  rcases c.exhaust Z full fair with rfl | rfl
  · exact False.elim (short.ne t.symm)
  · exact t.symm

theorem old_own_head_le_maximum_except_other (v : Price) (hp : Positive v)
    {b : ℝ} (max : MaximalPotential v b) {X Y : Bills}
    (c : ExhaustivePair v X Y) (g : G) (hg : g ∈ X 0)
    (notOther : (X 0).erase g ≠ Y 0) :
    val (v 0) ((X 0).erase g) ≤ b := by
  by_contra! hi
  exact notOther (old_physical_peeling v hp max c _ (erase_ssubset hg) hi)

theorem above_floor_atom_completes (v : Price) (hp : Positive v)
    {b : ℝ} (max : MaximalPotential v b) (g : G) (hi : b < v 0 g) :
    ∃ Z : Bills, Full Z ∧ EFX v Z ∧ Z 0 = {g} := by
  let L : Finset G := univ.erase g
  have two : 1 < L.card := by
    have cg : L.card + 1 = k + 3 := by
      simp [L]
    omega
  obtain ⟨x,hx,y,hy,d⟩ := one_lt_card.mp two
  have gx : x ≠ g := (mem_erase.mp hx).1
  have gy : y ≠ g := (mem_erase.mp hy).1
  let T : Finset G := {g}
  let U : Finset G := {x}
  let V : Finset G := {y}
  have singleton_paid (i : Agent) (a c : G) :
      TwoRow.Pays (v i) ({a} : Finset G) {c} := by
    intro s hs
    have es : s = c := mem_singleton.mp hs
    subst s
    simpa [TwoRow.cash,val] using (hp i a).le
  have dtU : Disjoint U T := by simpa [U,T] using gx
  have dtV : Disjoint V T := by simpa [V,T] using gy
  have uv : Disjoint U V := by simpa [U,V] using d
  exact full_at_fresh_seat v hp max T U V (by simpa [T,val] using hi)
    dtU dtV uv (singleton_nonempty _) (singleton_nonempty _)
    (singleton_paid 1 x g) (singleton_paid 2 y g)
    (singleton_paid 1 x y) (singleton_paid 2 y x)

theorem atomic_le_maximum_if_no_bare (v : Price) (hp : Positive v)
    {b : ℝ} (max : MaximalPotential v b) {X Y : Bills}
    (c : ExhaustivePair v X Y) (g : G)
    (nx : X 0 ≠ {g}) (ny : Y 0 ≠ {g}) : v 0 g ≤ b := by
  by_contra! above
  obtain ⟨Z,full,fair,only⟩ := above_floor_atom_completes v hp max g above
  rcases c.exhaust Z full fair with rfl | rfl
  · exact nx only
  · exact ny only

end AllocationTheory.AllInventory
