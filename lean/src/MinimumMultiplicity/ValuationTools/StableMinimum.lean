import MinimumMultiplicity.ValuationTools.FiniteRepricing
namespace ValuationTools.FiniteRepricing
open Finset
variable {A G : Type} [Fintype A] [Fintype G] [DecidableEq A] [DecidableEq G]
theorem smaller_scale (v : A → G → ℝ) {ε δ : ℝ}
    (h : Preserves v (bump v ε)) (lo : 0 ≤ δ) (hi : δ ≤ ε) : Preserves v (bump v δ) := by
  intro i S T old
  have big := h i S T old
  rw [bump_payment,bump_payment] at big ⊢
  by_cases yes : weight S ≤ weight T
  · linarith [mul_le_mul_of_nonneg_left yes lo]
  · have q := mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr (le_of_not_ge yes))
    linarith only [big,q]
theorem generic_from_scale (v : A → G → ℝ) (ε : ℝ) (ep : 0 < ε)
    (h : Preserves v (bump v ε)) : Generic (bump v ε) := by
  intro i S T eq
  rcases lt_trichotomy (payment v i S) (payment v i T) with l|old|r
  · exact (ne_of_lt (h i S T l) eq).elim
  · rw [bump_payment,bump_payment,old] at eq
    exact weight_injective (mul_left_cancel₀ (ne_of_gt ep) (add_left_cancel eq))
  · exact (ne_of_lt (h i T S r) eq.symm).elim

theorem nearby (v : A → G → ℝ) (nn : Nonnegative v) (r : ℝ) (pos : 0 < r) :
    ∃ w : A → G → ℝ, Positive w ∧ Generic w ∧ Preserves v w ∧
      (∀ i g, |w i g-v i g| < r) ∧ fairMaps w ⊆ fairMaps v := by
  classical
  obtain ⟨ε,ep,h⟩ := one_scale v
  let L := weight (univ : Finset G) + 1
  have lp : 0 < L := add_pos_of_nonneg_of_pos (weight_nonneg _) zero_lt_one
  let η := min ε ((r / L) / 2)
  have ηp : 0 < η := (lt_min_iff).mpr ⟨ep,half_pos (div_pos pos lp)⟩
  have ηle : η ≤ ε := min_le_left _ _
  have ηlt : η < r/L := (min_le_right _ _).trans_lt (half_lt_self (div_pos pos lp))
  have hη := smaller_scale v h ηp.le ηle
  refine ⟨bump v η,fun i g => add_pos_of_nonneg_of_pos (nn i g) (mul_pos ηp (positive_binary g)),
    generic_from_scale _ _ ηp hη,hη,?_,inclusion _ _ hη⟩
  intro i g
  have sum : binary g ≤ weight (univ : Finset G) := by
    have eq := Finset.sum_erase_add (univ : Finset G) binary (mem_univ g)
    have non := weight_nonneg ((univ : Finset G).erase g)
    change 0 ≤ ∑ x ∈ (univ : Finset G).erase g, binary x at non
    change binary g ≤ ∑ x : G, binary x
    linarith
  have up : binary g ≤ L := by dsimp [L];linarith
  have lim := (lt_div_iff₀ lp).mp ηlt
  change |v i g + η * binary g - v i g| < r
  rw [add_sub_cancel_left,abs_of_pos (mul_pos ηp (positive_binary g))]
  exact (mul_le_mul_of_nonneg_left up ηp.le).trans_lt lim

theorem same_maps_near_minimizer (v : A → G → ℝ) (nn : Nonnegative v)
    (minimum : IsLeast (allCounts A G) (count v)) (r : ℝ) (rp : 0 < r) :
    ∃ w : A → G → ℝ, Positive w ∧ Generic w ∧ Preserves v w ∧
      (∀ i g, |w i g-v i g| < r) ∧ fairMaps w = fairMaps v := by
  obtain ⟨w,p,g,pr,close,inc⟩ := nearby v nn r rp
  have low := minimum.2 (show count w ∈ allCounts A G from ⟨w,fun i x => (p i x).le,rfl⟩)
  exact ⟨w,p,g,pr,close,Finset.eq_of_subset_of_card_le inc low⟩
end ValuationTools.FiniteRepricing
