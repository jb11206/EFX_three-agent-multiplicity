import MinimumMultiplicity.AllocationTheory.ChoicePair0
import MinimumMultiplicity.AllocationTheory.ChoicePair1
import MinimumMultiplicity.AllocationTheory.ChoicePair2
import MinimumMultiplicity.AllocationTheory.ChoicePair3
import MinimumMultiplicity.AllocationTheory.ChoicePair4
import MinimumMultiplicity.AllocationTheory.ChoicePair5
import MinimumMultiplicity.AllocationTheory.ChoicePair6
namespace AllocationTheory.Incidence
open ValuationTools.FiniteRepricing
def settledDuoKeys : List (List Nat) := [duo0.key,duo1.key,duo2.key,duo3.key,duo4.key,duo5.key,duo6.key]
theorem paid_settledDuo (L : List Nat) (h : L∈settledDuoKeys) : CodePaid L := by
  simp only [settledDuoKeys,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact duo0_paid
  · exact duo1_paid
  · exact duo2_paid
  · exact duo3_paid
  · exact duo4_paid
  · exact duo5_paid
  · exact duo6_paid
def beyondTwoCodes := adaptiveCodes.filter (fun l=>!settledDuoKeys.contains l)

theorem exact_nine_of_beyondTwo
    (single : ∀ X Y : Owner, X≠Y → (∃ i,(packet X i).card=1) → Paid (X,Y))
    (repo : ∀ l∈beyondTwoCodes, CodePaid l) : IsLeast (allCounts A G) 3 := by
  apply exact_nine_of_adaptive single
  intro l hl; by_cases h : l∈settledDuoKeys
  · exact paid_settledDuo l h
  · exact repo l (List.mem_filter.mpr ⟨hl,by simpa using h⟩)
end AllocationTheory.Incidence
