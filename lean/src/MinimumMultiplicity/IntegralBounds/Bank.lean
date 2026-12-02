import MinimumMultiplicity.IntegralBounds.Farkas
namespace IntegralBounds
open Finset
structure Entry where
  row : Nat
  left : Nat
  right : Nat
  priced : Bool
  deriving DecidableEq, Inhabited

def digit (width m k : Nat) : Nat :=
  if width = 1 then (if m.testBit k then 1 else 0)
  else (m >>> (width*k)) % (2^width)
def coefficients (width : Nat) (a : Entry) (k : Nat) : Int :=
  (digit width a.left k : Int) - digit width a.right k
def value (d width : Nat) (x : Nat → ℝ) (m : Nat) : ℝ :=
  ∑ k ∈ range d, (digit width m k : ℝ) * x k
theorem entry_dot (d width : Nat) (x : Nat → ℝ) (a : Entry) :
    dot d x (coefficients width a) = value d width x a.left - value d width x a.right := by
  simp [dot, coefficients, value, sub_mul, Finset.sum_sub_distrib]
def Aligned (d width : Nat) (entries : Nat → Entry) (x : Nat → Nat → ℝ)
    (u : Nat → Prop) : Prop :=
  ∀ j, (entries j).priced = true →
    (u j ↔ value d width (x (entries j).row) (entries j).right ≤
      value d width (x (entries j).row) (entries j).left)
def onRow (entries : Nat → Entry) (r j : Nat) : Bool :=
  (entries j).priced && (entries j).row == r
theorem rowSem {d width : Nat} {e : Nat → Entry} {x : Nat → Nat → ℝ} {u : Nat → Prop}
    (aligned : Aligned d width e x u) (r : Nat) :
    PriceSemantics d (x r) (fun j => coefficients width (e j)) (onRow e r) u := by
  intro j hj
  obtain ⟨p,h⟩ := Bool.and_eq_true_iff.mp hj
  have eq : (e j).row = r := by simpa using h
  rw [entry_dot, sub_nonneg, ← eq]
  exact aligned j p
end IntegralBounds
