import MinimumMultiplicity.ValuationTools.Family00
import MinimumMultiplicity.ValuationTools.Family01
import MinimumMultiplicity.ValuationTools.Family02
import MinimumMultiplicity.ValuationTools.Family10
import MinimumMultiplicity.ValuationTools.Family11
import MinimumMultiplicity.ValuationTools.Family12
import MinimumMultiplicity.ValuationTools.Family20
import MinimumMultiplicity.ValuationTools.Family21
import MinimumMultiplicity.ValuationTools.Family22
namespace ValuationTools.SharpFamily
theorem exact_of_ledger (k : Nat) (p : Marks) (n : I → Nat) (L : Ledger k p n) : Exact p n := by
  generalize e0 : p 0 = x0
  generalize e1 : p 1 = x1
  generalize e2 : p 2 = x2
  generalize e3 : p 3 = x3
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> fin_cases x3
  · have e : p = p0000 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed0000 k n L
  · have e : p = p0001 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed0001 k n L
  · have e : p = p0002 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed0002 k n L
  · have e : p = p0010 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed0010 k n L
  · have e : p = p0011 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed0011 k n L
  · have e : p = p0012 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed0012 k n L
  · have e : p = p0020 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed0020 k n L
  · have e : p = p0021 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed0021 k n L
  · have e : p = p0022 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed0022 k n L
  · have e : p = p0100 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed0100 k n L
  · have e : p = p0101 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed0101 k n L
  · have e : p = p0102 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed0102 k n L
  · have e : p = p0110 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed0110 k n L
  · have e : p = p0111 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed0111 k n L
  · have e : p = p0112 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed0112 k n L
  · have e : p = p0120 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed0120 k n L
  · have e : p = p0121 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed0121 k n L
  · have e : p = p0122 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed0122 k n L
  · have e : p = p0200 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed0200 k n L
  · have e : p = p0201 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed0201 k n L
  · have e : p = p0202 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed0202 k n L
  · have e : p = p0210 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed0210 k n L
  · have e : p = p0211 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed0211 k n L
  · have e : p = p0212 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed0212 k n L
  · have e : p = p0220 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed0220 k n L
  · have e : p = p0221 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed0221 k n L
  · have e : p = p0222 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed0222 k n L
  · have e : p = p1000 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed1000 k n L
  · have e : p = p1001 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed1001 k n L
  · have e : p = p1002 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed1002 k n L
  · have e : p = p1010 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed1010 k n L
  · have e : p = p1011 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed1011 k n L
  · have e : p = p1012 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed1012 k n L
  · have e : p = p1020 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed1020 k n L
  · have e : p = p1021 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed1021 k n L
  · have e : p = p1022 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed1022 k n L
  · have e : p = p1100 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed1100 k n L
  · have e : p = p1101 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed1101 k n L
  · have e : p = p1102 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed1102 k n L
  · have e : p = p1110 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed1110 k n L
  · have e : p = p1111 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed1111 k n L
  · have e : p = p1112 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed1112 k n L
  · have e : p = p1120 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed1120 k n L
  · have e : p = p1121 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed1121 k n L
  · have e : p = p1122 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed1122 k n L
  · have e : p = p1200 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed1200 k n L
  · have e : p = p1201 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed1201 k n L
  · have e : p = p1202 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed1202 k n L
  · have e : p = p1210 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed1210 k n L
  · have e : p = p1211 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed1211 k n L
  · have e : p = p1212 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed1212 k n L
  · have e : p = p1220 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed1220 k n L
  · have e : p = p1221 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed1221 k n L
  · have e : p = p1222 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed1222 k n L
  · have e : p = p2000 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed2000 k n L
  · have e : p = p2001 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed2001 k n L
  · have e : p = p2002 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed2002 k n L
  · have e : p = p2010 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed2010 k n L
  · have e : p = p2011 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed2011 k n L
  · have e : p = p2012 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed2012 k n L
  · have e : p = p2020 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed2020 k n L
  · have e : p = p2021 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed2021 k n L
  · have e : p = p2022 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed2022 k n L
  · have e : p = p2100 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed2100 k n L
  · have e : p = p2101 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed2101 k n L
  · have e : p = p2102 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed2102 k n L
  · have e : p = p2110 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed2110 k n L
  · have e : p = p2111 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed2111 k n L
  · have e : p = p2112 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed2112 k n L
  · have e : p = p2120 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed2120 k n L
  · have e : p = p2121 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed2121 k n L
  · have e : p = p2122 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed2122 k n L
  · have e : p = p2200 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed2200 k n L
  · have e : p = p2201 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed2201 k n L
  · have e : p = p2202 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed2202 k n L
  · have e : p = p2210 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed2210 k n L
  · have e : p = p2211 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed2211 k n L
  · have e : p = p2212 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed2212 k n L
  · have e : p = p2220 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed2220 k n L
  · have e : p = p2221 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed2221 k n L
  · have e : p = p2222 := by
      funext g;fin_cases g <;> first | exact e0 | exact e1 | exact e2 | exact e3
    subst p;exact fixed2222 k n L
end ValuationTools.SharpFamily
