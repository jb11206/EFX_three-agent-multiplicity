import MinimumMultiplicity.AllocationTheory.UniqueDoubleBoard
import MinimumMultiplicity.AllocationTheory.TwoMarksNormalize

namespace AllocationTheory.AllInventory

open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

theorem no_common_two_attaining_wide_board (v : Price) (hp : Positive v)
    (gen : ∀ i, DistinctRow (v i)) {X Y : Bills} (pair : ExhaustivePair v X Y)
    (noc : NoCommonPackets X Y)
    (nx : ∀ i, 2 ≤ (X i).card) (ny : ∀ i, 2 ≤ (Y i).card) :
    (∃ i, 4 ≤ (X i).card) ∨ ∃ i, 4 ≤ (Y i).card := by
  classical
  obtain ⟨b,mb,split,_,_⟩ := no_common_quote_split hp gen pair noc
  have cov (i : Agent) : AttainsQuote v i X (b i) ∨ AttainsQuote v i Y (b i) := by
    by_cases yy : AttainsQuote v i Y (b i)
    · exact Or.inr yy
    · exact Or.inl ((split i).mpr yy)
  have pay {U V : Bills} (old : ExhaustivePair v U V) (no : NoCommonPackets U V)
      (nu : ∀ i, 2 ≤ (U i).card)
      (i j : Agent) (ne : i ≠ j) (aa : AttainsQuote v i U (b i))
      (ab : AttainsQuote v j U (b j)) : ∃ t,4 ≤ (U t).card := by
    obtain ⟨r,r0,r1⟩ := name_two_physical_rows i j ne
    obtain ⟨m0,m1,a0,a1⟩ := relabel_two_quotes v U r b mb (r0.symm ▸ aa) (r1.symm ▸ ab)
    let W := reorder U r
    let V' := reorder V r
    let w := rowPrice r v
    let F := W 0
    let P := W 1
    let Q := W 2
    have vv : (![F,P,Q] : Bills) = W := by
      funext a
      fin_cases a <;> rfl
    have old' : ExhaustivePair w (![F,P,Q] : Bills) V' := vv ▸ old.relabel r
    have wide := unique_active_double_board_width w (fun i => hp (r i)) (fun i => gen (r i))
      m0 m1 F P Q V' old' (fun a h => no (r 0) (r a) h.symm)
      (fun a h => no (r 1) (r a) h.symm) (nu (r 0)) (nu (r 1)) (vv ▸ a0) (vv ▸ a1)
    exact ⟨r 2,wide⟩
  rcases one_board_has_two_labels _ _ cov with ⟨i,j,ne,a,c⟩ | ⟨i,j,ne,a,c⟩
  · exact Or.inl (pay pair noc nx i j ne a c)
  · exact Or.inr (pay pair.swap (fun i j h => noc j i h.symm) ny i j ne a c)

theorem no_common_all_triple_exact_pair (v : Price) (hp : Positive v)
    (gen : ∀ i, DistinctRow (v i)) {X Y : Bills} (pair : ExhaustivePair v X Y)
    (noc : NoCommonPackets X Y)
    (nx : ∀ i, (X i).card = 3) (ny : ∀ i, (Y i).card = 3) : False := by
  rcases no_common_two_attaining_wide_board v hp gen pair noc
      (fun i => (nx i).symm ▸ by decide) (fun i => (ny i).symm ▸ by decide) with
    ⟨i,h⟩ | ⟨i,h⟩
  · rw [nx i] at h; omega
  · rw [ny i] at h; omega

end AllocationTheory.AllInventory
