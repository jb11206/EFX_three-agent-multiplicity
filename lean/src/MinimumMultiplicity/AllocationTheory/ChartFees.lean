import MinimumMultiplicity.AllocationTheory.MaskLicensing

namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

theorem matched_budget_is_old_whole (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (i : Agent) : ∃ T, OldCatalogue X Y T ∧ val (v i) T=b i := by
  rcases c.matched i with ⟨j,jn,ac,p,q⟩ | ⟨j,jn,ac,p,q⟩
  · rcases quote_forwards v c i j jn c.fullX c.fairX ac with lt | lt
    · exact ⟨X i,Or.inl ⟨i,rfl⟩,le_antisymm lt p⟩
    · exact ⟨X j,Or.inl ⟨j,rfl⟩,le_antisymm lt q⟩
  · have bound := row_potential_ge_acceptable_pair v i (c.max i) Y c.fullY c.fairY j jn ac
    rcases min_le_iff.mp bound with lt | lt
    · exact ⟨Y i,Or.inr ⟨i,rfl⟩,le_antisymm lt p⟩
    · exact ⟨Y j,Or.inr ⟨j,rfl⟩,le_antisymm lt q⟩

theorem uncatalogued_head_strict (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (i : Agent) (T : Finset G)
    (fresh : ¬OldCatalogue X Y T) (weak : val (v i) T≤b i) : val (v i) T<b i := by
  have neq : val (v i) T≠b i := by
    intro eq
    obtain ⟨U,old,price⟩ := matched_budget_is_old_whole v c i
    exact fresh ((c.gen i (eq.trans price.symm)).symm ▸ old)
  exact lt_of_le_of_ne weak neq

end AllocationTheory.AllInventory

namespace AllocationTheory.NineMask
open AllocationTheory.AllInventory

theorem literal_packet_value (v : Prices) (board : Agent → Nat)
    (i j : Agent) (t : Good) (p h : Nat)
    (own : (stock board) i=packet p) (isHead : ((stock board) j).erase t=packet h)
    (fair : EFX v (stock board)) (ht : t∈(stock board) j) :
    AllInventory.val (v i) (packet h)≤AllInventory.val (v i) (packet p) := by
  rw [←own,←isHead]
  exact fair i j t ht

theorem paid_subsets (v : Prices) (m : Agent → Nat) (i : Agent)
    (n : ∀ g,0≤v i g) (f : ∀ j≠i, ∀ h∈stock m j,
       AllInventory.val (v i) ((stock m j).erase h)≤AllInventory.val (v i) (stock m i)) :
    Accepts v i (stock m) i := by
  intro j g gi
  by_cases q : j=i
  · subst j
    exact val_erase_le (v i) n g (stock m i) gi
  · exact f j q g gi

end AllocationTheory.NineMask
