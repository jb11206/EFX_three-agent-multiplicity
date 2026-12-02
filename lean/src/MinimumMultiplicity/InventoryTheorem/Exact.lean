import MinimumMultiplicity.InventoryTheorem.Dispatch
import MinimumMultiplicity.Stationary.StationaryGauge
import MinimumMultiplicity.MinimumTransfer
import MinimumMultiplicity.LiteralEFX

namespace InventoryTheorem.Dispatch

open Finset AllocationTheory AllocationTheory.AllInventory ValuationTools.FiniteRepricing

theorem exhaustive_impossible {k : Nat} {v : Agent → Fin (k+3) → ℝ}
    {X Y : Agent → Finset (Fin (k+3))}
    (pos : AllInventory.Positive v) (gen : ∀ i, DistinctRow (v i))
    (stocks : ExhaustivePair v X Y)
    (wideX : ∀ i,2≤(X i).card) (wideY : ∀ i,2≤(Y i).card) : False :=
  exhaustive_impossible_of_crossed
    (fun q ne f stay wX wY cross => StationaryGauge.stationary_cross_exit q ne f stay wX wY cross)
    pos gen stocks wideX wideY

theorem unrestricted_lower (G : Type) [Fintype G] [DecidableEq G]
    (large : 4 ≤ Fintype.card G) (v : Fin 3 → G → ℝ)
    (nn : Nonnegative v) : 3 ≤ count v :=
  MinimumTransfer.weak_lower
    (MinimumTransfer.nonbare_of_native exhaustive_impossible) G large v nn

theorem unrestricted_minimum (G : Type) [Fintype G] [DecidableEq G]
    (large : 4 ≤ Fintype.card G) : IsLeast (allCounts (Fin 3) G) 3 :=
  MinimumTransfer.exact_of_native exhaustive_impossible G large

theorem answers_original_literal_question : LiteralEFX.Answer :=
  LiteralEFX.report unrestricted_minimum

end InventoryTheorem.Dispatch
