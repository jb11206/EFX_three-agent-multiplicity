import MinimumMultiplicity.ValuationTools.HouseConeSmall0
import MinimumMultiplicity.ValuationTools.HouseConeSmall1
import MinimumMultiplicity.ValuationTools.HouseConeSmall2
import MinimumMultiplicity.ValuationTools.HouseConeSmall3
import MinimumMultiplicity.ValuationTools.HouseConeSmall4
import MinimumMultiplicity.ValuationTools.HouseConeSmall5
import MinimumMultiplicity.ValuationTools.HouseConeSmall6
import MinimumMultiplicity.ValuationTools.HouseConeSmall7
import MinimumMultiplicity.ValuationTools.HouseConeSmall8
import MinimumMultiplicity.ValuationTools.HouseConeSmall9
import MinimumMultiplicity.ValuationTools.HouseConeSmall10
namespace ValuationTools.TwoHouse
theorem algebraSmall (w : W) (stock : Stock w) (width : ∀ i, w.r i = 0) : ThreePlans w := by
  by_cases g0 : 0 ≤ w.b 0 - w.v 0 - w.r 0
  ·
    by_cases g1 : 0 ≤ w.c 0 - w.v 0 - w.r 0
    ·
      exact leafSmall10 w stock width g0 g1
    · have g1 : 0 ≤ w.v 0 + w.r 0 - w.c 0 := by linarith only [g1]
      by_cases g2 : 0 ≤ w.b 1 - w.c 1
      ·
        exact leafSmall9 w stock width g0 g1 g2
      · have g2 : 0 ≤ w.c 1 - w.b 1 := by linarith only [g2]
        exact leafSmall8 w stock width g0 g1 g2
  · have g0 : 0 ≤ w.v 0 + w.r 0 - w.b 0 := by linarith only [g0]
    by_cases g1 : 0 ≤ w.c 0 - w.v 0 - w.r 0
    ·
      by_cases g3 : 0 ≤ w.c 2 - w.b 2
      ·
        exact leafSmall7 w stock width g0 g1 g3
      · have g3 : 0 ≤ w.b 2 - w.c 2 := by linarith only [g3]
        exact leafSmall6 w stock width g0 g1 g3
    · have g1 : 0 ≤ w.v 0 + w.r 0 - w.c 0 := by linarith only [g1]
      by_cases g2 : 0 ≤ w.b 1 - w.c 1
      ·
        by_cases g3 : 0 ≤ w.c 2 - w.b 2
        ·
          exact leafSmall5 w stock width g0 g1 g2 g3
        · have g3 : 0 ≤ w.b 2 - w.c 2 := by linarith only [g3]
          by_cases g6 : 0 ≤ w.v 1 + w.r 1 - w.c 1 - w.u 1
          ·
            exact leafSmall4 w stock width g0 g1 g2 g3 g6
          · have g6 : 0 ≤ w.c 1 + w.u 1 - w.v 1 - w.r 1 := by linarith only [g6]
            exact leafSmall3 w stock width g0 g1 g2 g3 g6
      · have g2 : 0 ≤ w.c 1 - w.b 1 := by linarith only [g2]
        by_cases g3 : 0 ≤ w.c 2 - w.b 2
        ·
          by_cases g7 : 0 ≤ w.v 2 + w.r 2 - w.b 2 - w.u 2
          ·
            exact leafSmall2 w stock width g0 g1 g2 g3 g7
          · have g7 : 0 ≤ w.b 2 + w.u 2 - w.v 2 - w.r 2 := by linarith only [g7]
            exact leafSmall1 w stock width g0 g1 g2 g3 g7
        · have g3 : 0 ≤ w.b 2 - w.c 2 := by linarith only [g3]
          exact leafSmall0 w stock width g0 g1 g2 g3
end ValuationTools.TwoHouse
