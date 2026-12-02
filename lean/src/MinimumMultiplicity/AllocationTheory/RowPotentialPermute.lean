import MinimumMultiplicity.AllocationTheory.RowPotentialTools

namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

private theorem outsider_exists (v : Price) (X : Bills) :
    (Accepts v 1 X 2 ∨ Accepts v 2 X 2) ↔
      ∃ j : Agent, j≠0 ∧ Accepts v j X 2 := by
  constructor
  · rintro (l|r)
    · exact ⟨1,by decide,l⟩
    · exact ⟨2,by decide,r⟩
  · rintro ⟨j,jn,jf⟩
    fin_cases j
    · exact False.elim (jn rfl)
    · exact Or.inl jf
    · exact Or.inr jf

private theorem admissible_fixed_primary (v : Price) (r : Equiv.Perm Agent)
    (r0 : r 0=0) (X : Bills) : Admissible (rowPrice r v) X ↔ Admissible v X := by
  have primary : (rowPrice r v) 0=v 0 := by simp [rowPrice,r0]
  have pp (x : Agent) : Accepts (rowPrice r v) 0 X x ↔ Accepts v 0 X x := by
    unfold Accepts
    rw [primary]
  have out : (∃ j : Agent, j≠0 ∧ Accepts (rowPrice r v) j X 2) ↔
      ∃ j : Agent, j≠0 ∧ Accepts v j X 2 := by
    constructor
    · rintro ⟨j,jn,h⟩
      refine ⟨r j,?_,h⟩
      intro e; exact jn (r.injective (e.trans r0.symm))
    · rintro ⟨j,jn,h⟩
      refine ⟨r.symm j,?_,?_⟩
      · intro z
        exact jn ((r.apply_symm_apply j).symm.trans ((congrArg r z).trans r0))
      · change Accepts v (r (r.symm j)) X 2
        simpa only [r.apply_symm_apply] using h
  unfold Admissible
  rw [pp 0,pp 1,outsider_exists (rowPrice r v),outsider_exists v,out]

theorem maximal_potential_fixed_primary (v : Price) (r : Equiv.Perm Agent)
    (r0 : r 0=0) (b : ℝ) : MaximalPotential (rowPrice r v) b ↔ MaximalPotential v b := by
  have same (X : Bills) : potential (rowPrice r v) X=potential v X := by
    simp [potential,rowPrice,r0]
  constructor
  · rintro ⟨X,hX,ex,up⟩
    refine ⟨X,(admissible_fixed_primary v r r0 X).mp hX,ex.trans (same X),?_⟩
    intro Y hy
    rw [←same]
    exact up Y ((admissible_fixed_primary v r r0 Y).mpr hy)
  · rintro ⟨X,hX,ex,up⟩
    refine ⟨X,(admissible_fixed_primary v r r0 X).mpr hX,ex.trans (same X).symm,?_⟩
    intro Y hy
    rw [same]
    exact up Y ((admissible_fixed_primary v r r0 Y).mp hy)

theorem row_potential_reprice (v : Price) (r : Equiv.Perm Agent) (i : Agent) (b : ℝ) :
    RowPotential (rowPrice r v) i b ↔ RowPotential v (r i) b := by
  let s : Equiv.Perm Agent := (Equiv.swap 0 i).trans r
  let t : Equiv.Perm Agent := Equiv.swap 0 (r i)
  let p : Equiv.Perm Agent := s.trans t.symm
  have s0 : s 0=r i := by simp [s]
  have t0 : t 0=r i := Equiv.swap_apply_left ..
  have p0 : p 0=0 := by
    change t.symm (s 0)=0
    rw [s0,←t0,t.symm_apply_apply]
  have comp : rowPrice (Equiv.swap 0 i) (rowPrice r v)=rowPrice p (rowPrice t v) := by
    funext j
    change v (s j)=v (t (t.symm (s j)))
    rw [t.apply_symm_apply]
  change MaximalPotential (rowPrice (Equiv.swap 0 i) (rowPrice r v)) b ↔
    MaximalPotential (rowPrice t v) b
  rw [comp]
  exact maximal_potential_fixed_primary (rowPrice t v) p p0 b

end AllocationTheory.AllInventory
