import MinimumMultiplicity.Singletons.OneBare
import MinimumMultiplicity.SingletonDonation.PureDonationFloorRule

namespace AllocationTheory.Singletons
open Finset ValuationTools.FiniteRepricing
open AllocationTheory.AllInventory (Agent)
theorem wide_law_paid : OneBare.WideLaw := by
  intro t v p g h bare owned next donor bank
  exact (not_le_of_gt p.small)
    (weak_three_of_pure_donation (by omega) v (fun i j=>(p.positive i j).le)
      p.ne p.oldX p.oldY bare owned next donor bank)

theorem weak_three_of_one_bare {m:Nat} (hm:3≤m) (v:Agent→Fin m→ℝ)
    (nn:Nonnegative v) {X:Fin m→Agent} (fx:Fair v X) (i:Agent) (bare:(packet X i).card=1) :
    3≤count v :=OneBare.weak_of_one wide_law_paid hm v nn fx i bare

end AllocationTheory.Singletons
