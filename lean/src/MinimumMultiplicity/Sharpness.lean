import MinimumMultiplicity.ValuationTools.EveryLargeInventory
import MinimumMultiplicity.ValuationTools.FiniteRepricing

namespace Sharpness

theorem three_mem_allCounts (G : Type) [Fintype G] [DecidableEq G]
    (h : 4 ≤ Fintype.card G) : 3 ∈ ValuationTools.FiniteRepricing.allCounts (Fin 3) G := by
  classical
  obtain ⟨v, pos, _, _, card⟩ := ValuationTools.TwoHouse.positive_witness_everywhere G h
  exact ⟨v, fun i g => (pos i g).le, card⟩

end Sharpness
