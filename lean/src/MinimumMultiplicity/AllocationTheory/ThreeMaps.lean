import MinimumMultiplicity.AllocationTheory.PhysicalChart
namespace AllocationTheory
open Finset ValuationTools.FiniteRepricing

abbrev Row := Fin 3
abbrev Item := Fin 9
abbrev Residual := Fin 6

theorem three_count_of_three {A G : Type} [Fintype A] [Fintype G] [DecidableEq A] [DecidableEq G]
    {v : A → G → ℝ} {X Y Z : G → A} (xy : X ≠ Y) (xz : X ≠ Z) (yz : Y ≠ Z)
    (fx : Fair v X) (fy : Fair v Y) (fz : Fair v Z) : 3 ≤ count v := by
  classical
  have sub : ({X, Y, Z} : Finset (G → A)) ⊆ fairMaps v := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    exact Finset.mem_filter.mpr ⟨mem_univ _,hw.elim (fun eq => eq ▸ fx) (fun alt => alt.elim (fun eq => eq ▸ fy) (fun eq => eq ▸ fz))⟩
  simpa [count,xy,xz,yz] using Finset.card_le_card sub

end AllocationTheory
