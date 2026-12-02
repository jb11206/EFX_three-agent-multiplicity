import MinimumMultiplicity.ValuationTools.HouseMount
namespace ValuationTools.SharpFamily
abbrev I := Fin 3
abbrev Marks := Fin 4 → I
def core (k : Nat) (i : I) : Fin 4 → Nat :=
  ![![3,3*k+2,3*k+1,0], ![1,3,2,0], ![2,1,3,0]] i
def extra (i : I) : Nat := if i = 0 then 3 else 0
def pay (k : Nat) (i : I) (p : Marks) (n : I → Nat) (j : I) : Nat :=
    (if p 0 = j then core k i 0 else 0) + (if p 1 = j then core k i 1 else 0) +
    (if p 2 = j then core k i 2 else 0) + (if p 3 = j then core k i 3 else 0) + n j * extra i
structure Ledger (k : Nat) (p : Marks) (n : I → Nat) : Prop where
  count : n 0 + n 1 + n 2 = k
  eraseCore : ∀ i g, p g ≠ i → pay k i p n (p g) ≤ pay k i p n i + core k i g
  eraseExtra : ∀ i j, i ≠ j → 0 < n j → pay k i p n j ≤ pay k i p n i + extra i
def Exact (p : Marks) (n : I → Nat) := p 0 = 0 ∧ p 1 = 1 ∧ p 2 = 2 ∧ n 1 = 0 ∧ n 2 = 0
end ValuationTools.SharpFamily
