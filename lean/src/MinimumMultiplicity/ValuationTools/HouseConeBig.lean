import MinimumMultiplicity.ValuationTools.HouseConeBig0
import MinimumMultiplicity.ValuationTools.HouseConeBig1
import MinimumMultiplicity.ValuationTools.HouseConeBig2
import MinimumMultiplicity.ValuationTools.HouseConeBig3
import MinimumMultiplicity.ValuationTools.HouseConeBig4
import MinimumMultiplicity.ValuationTools.HouseConeBig5
import MinimumMultiplicity.ValuationTools.HouseConeBig6
import MinimumMultiplicity.ValuationTools.HouseConeBig7
import MinimumMultiplicity.ValuationTools.HouseConeBig8
import MinimumMultiplicity.ValuationTools.HouseConeBig9
import MinimumMultiplicity.ValuationTools.HouseConeBig10
import MinimumMultiplicity.ValuationTools.HouseConeBig11
import MinimumMultiplicity.ValuationTools.HouseConeBig12
namespace ValuationTools.TwoHouse
theorem algebraBig (w : W) (stock : Stock w) (width : 0 ≤ w.r 0 - w.v 0) : ThreePlans w := by
  by_cases g0 : 0 ≤ w.b 0 - w.v 0 - w.r 0
  ·
    by_cases g1 : 0 ≤ w.c 0 - w.v 0 - w.r 0
    ·
      exact leafBig12 w stock width g0 g1
    · have g1 : 0 ≤ w.v 0 + w.r 0 - w.c 0 := by linarith only [g1]
      by_cases g2 : 0 ≤ w.b 1 - w.c 1
      ·
        exact leafBig11 w stock width g0 g1 g2
      · have g2 : 0 ≤ w.c 1 - w.b 1 := by linarith only [g2]
        exact leafBig10 w stock width g0 g1 g2
  · have g0 : 0 ≤ w.v 0 + w.r 0 - w.b 0 := by linarith only [g0]
    by_cases g1 : 0 ≤ w.c 0 - w.v 0 - w.r 0
    ·
      by_cases g3 : 0 ≤ w.c 2 - w.b 2
      ·
        exact leafBig9 w stock width g0 g1 g3
      · have g3 : 0 ≤ w.b 2 - w.c 2 := by linarith only [g3]
        exact leafBig8 w stock width g0 g1 g3
    · have g1 : 0 ≤ w.v 0 + w.r 0 - w.c 0 := by linarith only [g1]
      by_cases g2 : 0 ≤ w.b 1 - w.c 1
      ·
        by_cases g3 : 0 ≤ w.c 2 - w.b 2
        ·
          exact leafBig7 w stock width g0 g1 g2 g3
        · have g3 : 0 ≤ w.b 2 - w.c 2 := by linarith only [g3]
          by_cases g5 : 0 ≤ w.u 0 + w.r 0 - w.c 0
          ·
            exact leafBig6 w stock width g0 g1 g2 g3 g5
          · have g5 : 0 ≤ w.c 0 - w.u 0 - w.r 0 := by linarith only [g5]
            by_cases g6 : 0 ≤ w.v 1 + w.r 1 - w.c 1 - w.u 1
            ·
              exact leafBig5 w stock width g0 g1 g2 g3 g5 g6
            · have g6 : 0 ≤ w.c 1 + w.u 1 - w.v 1 - w.r 1 := by linarith only [g6]
              exact leafBig4 w stock width g0 g1 g2 g3 g5 g6
      · have g2 : 0 ≤ w.c 1 - w.b 1 := by linarith only [g2]
        by_cases g3 : 0 ≤ w.c 2 - w.b 2
        ·
          by_cases g4 : 0 ≤ w.u 0 + w.r 0 - w.b 0
          ·
            exact leafBig3 w stock width g0 g1 g2 g3 g4
          · have g4 : 0 ≤ w.b 0 - w.u 0 - w.r 0 := by linarith only [g4]
            by_cases g7 : 0 ≤ w.v 2 + w.r 2 - w.b 2 - w.u 2
            ·
              exact leafBig2 w stock width g0 g1 g2 g3 g4 g7
            · have g7 : 0 ≤ w.b 2 + w.u 2 - w.v 2 - w.r 2 := by linarith only [g7]
              exact leafBig1 w stock width g0 g1 g2 g3 g4 g7
        · have g3 : 0 ≤ w.b 2 - w.c 2 := by linarith only [g3]
          exact leafBig0 w stock width g0 g1 g2 g3
end ValuationTools.TwoHouse
