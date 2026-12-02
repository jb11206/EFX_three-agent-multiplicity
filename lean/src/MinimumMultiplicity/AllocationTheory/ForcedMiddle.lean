import MinimumMultiplicity.AllocationTheory.AllInventoryExistence
namespace AllocationTheory.AllInventory
variable {k : Nat}
local notation "Goods" => Fin (k+3)
local notation "Pay" => (Agent → Goods → ℝ)
local notation "Bundles" => (Agent → Finset Goods)

theorem middle_caps_opposite (v : Pay) (hp : Positive v) (X : Bundles)
    (hxy : val (v 0) (X 0) < val (v 0) (X 1))
    (maximal : ∀ Y, Admissible v Y → potential v Y ≤ potential v X)
    (D E : Finset Goods) (full : Full (![D,X 1,E] : Bundles))
    (i : Agent) (out : i=1 ∨ i=2) (acc : Accepts v i ![D,X 1,E] 2) :
    val (v 0) D ≤ val (v 0) (X 1) := by
  by_contra no
  have hi : potential v X < val (v 0) (X 1) := by
    rw [potential,min_eq_left hxy.le];exact hxy
  obtain ⟨Y,ad,inc⟩ := trim_expensive_piece v hp D (X 1) E full i out acc (potential v X) hi (lt_of_not_ge no)
  exact (not_lt_of_ge (maximal Y ad)) inc

theorem middle_completes (v : Pay) (hp : Positive v) (X : Bundles)
    (hxy : val (v 0) (X 0) < val (v 0) (X 1))
    (maximal : ∀ Y, Admissible v Y → potential v Y ≤ potential v X)
    (Y : Bundles) (full : Full Y) (fixed : Y 0=X 1)
    (left : Accepts v 1 Y 1) (right : Accepts v 2 Y 2) :
    (∀ i, val (v 0) (Y i) ≤ val (v 0) (Y 0)) ∧ EFX v Y := by
  have orderA (i : Agent) : val (v 0) (Y i) ≤ val (v 0) (Y 0) := by
    fin_cases i
    · exact le_rfl
    · let p : Equiv.Perm Agent := Equiv.ofBijective ![1,0,2] (by decide)
      have eq : reorder Y p = ![Y 1,X 1,Y 2] := by funext a;fin_cases a <;> first | exact fixed | rfl
      have ac : Accepts v 2 (reorder Y p) 2 := (accepts_reorder v 2 Y p 2).mpr right
      rw [eq] at ac
      rw [fixed];exact middle_caps_opposite v hp X hxy maximal (Y 1) (Y 2) (eq ▸ full_reorder Y full p) 2 (Or.inr rfl) ac
    · let p : Equiv.Perm Agent := Equiv.ofBijective ![2,0,1] (by decide)
      have eq : reorder Y p = ![Y 2,X 1,Y 1] := by funext a;fin_cases a <;> first | exact fixed | rfl
      have ac : Accepts v 1 (reorder Y p) 2 := (accepts_reorder v 1 Y p 2).mpr left
      rw [eq] at ac
      rw [fixed];exact middle_caps_opposite v hp X hxy maximal (Y 2) (Y 1) (eq ▸ full_reorder Y full p) 1 (Or.inl rfl) ac
  refine ⟨orderA,?_⟩
  intro i;fin_cases i
  · exact favorite_accepts v (fun i g => (hp i g).le) 0 Y 0 orderA
  · exact left
  · exact right
end AllocationTheory.AllInventory
