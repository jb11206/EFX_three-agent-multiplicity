import MinimumMultiplicity.ValuationTools.PhysicalHouse
namespace ValuationTools.TwoHouse
open Finset
abbrev I := Fin 3
structure W where
  b : I → ℝ
  c : I → ℝ
  u : I → ℝ
  v : I → ℝ
  r : I → ℝ
  d : I → ℝ
abbrev Plan := Fin 5 → I
def price (w : W) (i : I) : Fin 5 → ℝ := ![w.b i,w.c i,w.u i,w.v i,w.r i]
def drop (w : W) (i : I) : Fin 5 → ℝ := ![w.b i,w.c i,w.u i,w.v i,w.d i]
def pays (w : W) (i : I) (p : Plan) (j : I) : ℝ :=
  (if p 0 = j then w.b i else 0)
  +(if p 1 = j then w.c i else 0)
  +(if p 2 = j then w.u i else 0)
  +(if p 3 = j then w.v i else 0)
  +(if p 4 = j then w.r i else 0)
def Valid (w : W) (p : Plan) : Prop := ∀ i k, p k ≠ i → pays w i p (p k) - drop w i k ≤ pays w i p i
def Diff (p q : Plan) : Prop := ∃ k : Fin 4, p k.castSucc ≠ q k.castSucc
def ThreePlans (w : W) := ∃ p q s, Diff p q ∧ Diff p s ∧ Diff q s ∧ Valid w p ∧ Valid w q ∧ Valid w s
structure Stock (w : W) : Prop where
  r0h0 : 0 ≤ w.b 0
  r0h1 : 0 ≤ w.c 0
  r0h2 : 0 ≤ w.u 0
  r0h3 : 0 ≤ w.v 0
  r0h4 : 0 ≤ w.r 0
  r0h5 : 0 ≤ w.d 0
  r0h6 : 0 ≤ w.u 0 + w.v 0 + w.r 0
  r0h8 : 0 ≤ w.v 0 - w.u 0
  r0h9 : 0 ≤ w.d 0 - w.v 0
  r1h0 : 0 ≤ w.b 1
  r1h1 : 0 ≤ w.c 1
  r1h2 : 0 ≤ w.u 1
  r1h3 : 0 ≤ w.v 1
  r1h4 : 0 ≤ w.r 1
  r1h5 : 0 ≤ w.d 1
  r1h6 : 0 ≤ w.b 1 - w.v 1 - w.r 1
  r1h7 : 0 ≤ w.b 1 - w.u 1 - w.r 1
  r1h8 : 0 ≤ w.b 1 + w.d 1 - w.u 1 - w.v 1 - w.r 1
  r2h0 : 0 ≤ w.b 2
  r2h1 : 0 ≤ w.c 2
  r2h2 : 0 ≤ w.u 2
  r2h3 : 0 ≤ w.v 2
  r2h4 : 0 ≤ w.r 2
  r2h5 : 0 ≤ w.d 2
  r2h6 : 0 ≤ w.c 2 - w.v 2 - w.r 2
  r2h7 : 0 ≤ w.c 2 - w.u 2 - w.r 2
  r2h8 : 0 ≤ w.c 2 + w.d 2 - w.u 2 - w.v 2 - w.r 2
def p01022 : Plan := ![0,1,0,2,2]
def p01222 : Plan := ![0,1,2,2,2]
def p02111 : Plan := ![0,2,1,1,1]
def p10222 : Plan := ![1,0,2,2,2]
def p12000 : Plan := ![1,2,0,0,0]
def p12010 : Plan := ![1,2,0,1,0]
def p12020 : Plan := ![1,2,0,2,0]
def p12100 : Plan := ![1,2,1,0,0]
def p12200 : Plan := ![1,2,2,0,0]
def p20011 : Plan := ![2,0,0,1,1]
def p20111 : Plan := ![2,0,1,1,1]
def p21000 : Plan := ![2,1,0,0,0]
def p21100 : Plan := ![2,1,1,0,0]
def p21200 : Plan := ![2,1,2,0,0]
end ValuationTools.TwoHouse
