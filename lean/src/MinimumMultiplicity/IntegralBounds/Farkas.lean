import MinimumMultiplicity.IntegralBounds.Clause
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace IntegralBounds
open Finset

def dot (d : Nat) (x : Nat → ℝ) (f : Nat → Int) : ℝ :=
  ∑ k ∈ range d, (f k : ℝ) * x k
def weight (w : Nat × Int) : Int := if 0 < w.2 then -(w.1 : Int) else (w.1 : Int)
def coefficient (forms : Nat → Nat → Int) (ws : List (Nat × Int)) (k : Nat) : Int :=
  (ws.map fun w => weight w * forms w.2.natAbs k).sum
def weighted (d : Nat) (x : Nat → ℝ) (forms : Nat → Nat → Int)
    (ws : List (Nat × Int)) : ℝ :=
  (ws.map fun w => (weight w : ℝ) * dot d x (forms w.2.natAbs)).sum
theorem distribute (d : Nat) (x : Nat → ℝ) (forms : Nat → Nat → Int)
    (ws : List (Nat × Int)) : dot d x (coefficient forms ws) = weighted d x forms ws := by
  induction ws with
  | nil => simp [dot, coefficient, weighted]
  | cons w ws ih =>
    have step (k : Nat) : (coefficient forms (w::ws) k : ℝ) * x k =
        (weight w : ℝ) * ((forms w.2.natAbs k : ℝ) * x k) +
        (coefficient forms ws k : ℝ) * x k := by
      simp [coefficient, add_mul, mul_assoc]
    simp only [dot,step,Finset.sum_add_distrib,←Finset.mul_sum] at *
    rw [ih]; rfl
def PriceSemantics (d : Nat) (x : Nat → ℝ) (forms : Nat → Nat → Int)
    (priced : Nat → Bool) (u : Nat → Prop) : Prop :=
  ∀ j, priced j = true → (u j ↔ 0 ≤ dot d x (forms j))
def hasStrict (ws : List (Nat × Int)) := ws.any fun w => decide (0 < w.2) && (w.1 != 0)
theorem combine (d : Nat) (x : Nat → ℝ) (forms : Nat → Nat → Int)
    (u : Nat → Prop) (ws : List (Nat × Int))
    (ok : ∀ w ∈ ws, Anti u w.2 ∧ (u w.2.natAbs ↔ 0 ≤ dot d x (forms w.2.natAbs))) :
    0 ≤ weighted d x forms ws ∧
    (hasStrict ws = true → 0 < weighted d x forms ws) := by
  induction ws with
  | nil => simp [weighted,hasStrict]
  | cons w ws ih =>
    obtain ⟨anti, spec⟩ := ok w (.head ..)
    have tail := ih (fun a ha => ok a (.tail _ ha))
    have value : 0 ≤ (weight w : ℝ) * dot d x (forms w.2.natAbs) := by
      by_cases pos : 0 < w.2
      · have neg : dot d x (forms w.2.natAbs) < 0 := lt_of_not_ge (fun h => (by simpa [Anti,pos] using anti : ¬u w.2.natAbs) (spec.mpr h))
        simp only [weight,if_pos pos,Int.cast_neg,Int.cast_natCast,neg_mul]
        exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) neg.le)
      · have nn := spec.mp (by simpa [Anti,pos] using anti)
        simpa [weight,pos] using (mul_nonneg (Nat.cast_nonneg w.1) nn)
    change 0 ≤ _ + weighted d x forms ws ∧ (hasStrict (w::ws) = true → 0 < _ + weighted d x forms ws)
    refine ⟨add_nonneg value tail.1, ?_⟩
    intro strict
    have e : (decide (0 < w.2) && (w.1 != 0)) = true ∨ hasStrict ws = true := by
      simpa [hasStrict,Bool.or_eq_true] using strict
    rcases e with head | rest
    · obtain ⟨pos,nz⟩ := Bool.and_eq_true_iff.mp head
      have hp : 0 < w.2 := by simpa using pos
      have hw : (0:ℝ) < w.1 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by simpa using nz))
      have hn : dot d x (forms w.2.natAbs) < 0 := lt_of_not_ge (fun h => (by simpa [Anti,hp] using anti : ¬u w.2.natAbs) (spec.mpr h))
      exact add_pos_of_pos_of_nonneg (by simpa [weight,hp] using (neg_pos.mpr (mul_neg_of_pos_of_neg hw hn))) tail.1
    · exact add_pos_of_nonneg_of_pos value (tail.2 rest)

def checks (d : Nat) (forms : Nat → Nat → Int) (priced : Nat → Bool) (ls : List Int)
    (ws : List (Nat × Int)) : Bool :=
  hasStrict ws && (ws.all fun w => ls.contains w.2 && priced w.2.natAbs) &&
  ((List.range d).all fun k => coefficient forms ws k == 0)

theorem farkas (d : Nat) (x : Nat → ℝ) (forms : Nat → Nat → Int) (priced : Nat → Bool)
    (u : Nat → Prop) (sem : PriceSemantics d x forms priced u)
    (ls : List Int) (ws : List (Nat × Int)) (checked : checks d forms priced ls ws = true) :
    Clause u ls := by
  apply (clause_iff _ _).mpr; intro bad
  obtain ⟨both,zero⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨strict,support⟩ := Bool.and_eq_true_iff.mp both
  have pos := (combine d x forms u ws (fun w h => by
    obtain ⟨mem,paid⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp support w h)
    exact ⟨bad _ (by simpa using mem), sem _ paid⟩)).2 strict
  have ez (k : Nat) (hk : k ∈ Finset.range d) : coefficient forms ws k = 0 := by
    simpa using List.all_eq_true.mp zero k (List.mem_range.mpr (Finset.mem_range.mp hk))
  rw [← distribute, dot] at pos
  have z : (∑ k ∈ range d, (coefficient forms ws k : ℝ) * x k) = 0 :=
    Finset.sum_eq_zero (fun k hk => by simp [ez k hk])
  rw [z] at pos; exact (lt_irrefl _ pos)
end IntegralBounds
