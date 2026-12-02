import MinimumMultiplicity.ValuationTools.FiniteRepricing

namespace LiteralEFX
open Finset

def FairOwner {G : Type} [Fintype G] [DecidableEq G]
    (v : Fin 3 → G → ℝ) (owner : G → Fin 3) : Prop :=
  ∀ i j : Fin 3, i ≠ j → ∀ g : G, owner g = j →
    (∑ h ∈ univ.filter (fun h => owner h = j ∧ h ≠ g), v i h)
      ≤ ∑ h ∈ univ.filter (fun h => owner h = i), v i h

noncomputable def successes {G : Type} [Fintype G] [DecidableEq G]
    (v : Fin 3 → G → ℝ) : Finset (G → Fin 3) := by
  classical exact univ.filter (FairOwner v)

def Counts (G : Type) [Fintype G] [DecidableEq G] : Set Nat :=
  {n | ∃ v : Fin 3 → G → ℝ, (∀ i g, 0 ≤ v i g) ∧ (successes v).card = n}

theorem fair_iff {G : Type} [Fintype G] [DecidableEq G] (v : Fin 3 → G → ℝ)
    (owner : G → Fin 3) : FairOwner v owner ↔ ValuationTools.FiniteRepricing.Fair v owner := by
  classical
  have rem (j : Fin 3) (g : G) :
      (univ.filter (fun h => owner h = j)).erase g = univ.filter (fun h => owner h = j ∧ h ≠ g) := by
    ext h; simp [and_comm]
  unfold FairOwner ValuationTools.FiniteRepricing.Fair ValuationTools.FiniteRepricing.payment
    ValuationTools.FiniteRepricing.packet ValuationTools.TwoCuts.val
  simp only [rem, Finset.mem_filter, Finset.mem_univ, true_and]

theorem agrees (G : Type) [Fintype G] [DecidableEq G] :
    Counts G = ValuationTools.FiniteRepricing.allCounts (Fin 3) G := by
  classical
  have eq (v : Fin 3 → G → ℝ) : successes v = ValuationTools.FiniteRepricing.fairMaps v := by
    ext owner; simp [successes,ValuationTools.FiniteRepricing.fairMaps,fair_iff]
  ext n; simp only [Counts, ValuationTools.FiniteRepricing.allCounts, Set.mem_setOf_eq, eq,
    ValuationTools.FiniteRepricing.count,ValuationTools.FiniteRepricing.Nonnegative]

def Answer : Prop := ∀ (G : Type) [Fintype G] [DecidableEq G], 4 ≤ Fintype.card G →
    IsLeast (Counts G) 3

theorem report (h : ∀ (G : Type) [Fintype G] [DecidableEq G], 4 ≤ Fintype.card G →
    IsLeast (ValuationTools.FiniteRepricing.allCounts (Fin 3) G) 3) : Answer := by
  intro G instI instD large
  rw [agrees]
  exact h G large

end LiteralEFX
