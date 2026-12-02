import MinimumMultiplicity.InventoryTheorem.DoubleShadow
import MinimumMultiplicity.PartitionGeometry.GenuineQuotePair
import MinimumMultiplicity.PartitionGeometry.StationaryNoncrossing
import MinimumMultiplicity.AllocationTheory.RotationComplete

namespace InventoryTheorem.Dispatch
open Finset AllocationTheory AllocationTheory.AllInventory ValuationTools.FiniteRepricing
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => Agent → G → ℝ
local notation "Board" => Agent → Finset G

def FourCross (X Y : Board) (f : Agent) : Prop :=
  ∀ i j, i≠f → j≠f → (X i ∩ Y j).Nonempty

def CrossedStationaryExit (k : Nat) : Prop :=
  ∀ {v : Agent → Fin (k+3) → ℝ} {b : Agent → ℝ}
    {X Y : Agent → Finset (Fin (k+3))}, QuotePair v b X Y → X≠Y →
    ∀ f, X f=Y f → (∀ a,2≤(X a).card) → (∀ a,2≤(Y a).card) →
      FourCross X Y f → False

private theorem fewer_of_exhaustive {v : Price} {X Y : Board}
    (e : ExhaustivePair v X Y) (pos : AllInventory.Positive v) :
    ¬ 3≤count v := by
  classical
  let x := physicalOwner X e.fullX
  let y := physicalOwner Y e.fullY
  have px : packet x=X := funext (physical_packet X e.fullX)
  have py : packet y=Y := funext (physical_packet Y e.fullY)
  have sub : fairMaps v ⊆ ({x,y} : Finset (G→Agent)) := by
    intro z hz
    have fair : Fair v z := (mem_filter.mp hz).2
    have zz := InventoryTheorem.Cycle.packet_full z
    have zf := InventoryTheorem.Cycle.packet_efx (fun i g => (pos i g).le) fair
    have inj : Function.Injective (fun T : G→Agent => packet T) := by
      intro T S eq
      funext g
      have h : g ∈ packet T (T g) := mem_filter.mpr ⟨mem_univ _,rfl⟩
      change packet T=packet S at eq
      rw [eq] at h
      exact (mem_filter.mp h).2.symm
    rcases e.exhaust (packet z) zz zf with zx|zy
    · have h : z=x := inj (zx.trans px.symm)
      simp [h]
    · have h : z=y := inj (zy.trans py.symm)
      simp [h]
  have ne : x≠y := fun h => e.different (px.symm.trans ((congrArg packet h).trans py))
  have b := card_le_card sub
  rw [card_pair ne] at b
  change ¬3≤(fairMaps v).card
  omega

private theorem vector_perm : ∀ i j t : Agent, i≠j → i≠t → j≠t →
    Function.Bijective (![i,j,t] : Agent→Agent) := by decide

theorem exhaustive_impossible_of_crossed (crossed : CrossedStationaryExit k)
    {v : Price} {X Y : Board} (pos : AllInventory.Positive v)
    (gen : ∀ i, DistinctRow (v i)) (e : ExhaustivePair v X Y)
    (wideX : ∀ i,2≤(X i).card) (wideY : ∀ i,2≤(Y i).card) : False := by
  classical
  obtain ⟨b,q⟩ := InventoryTheorem.quote_pair_of_few pos gen e (fewer_of_exhaustive e pos)
  by_cases diff : DifferentPartitions X Y
  · by_cases shared : ∃ i j : Agent, X i=Y j
    · obtain ⟨i,j,eq⟩ := shared
      by_cases ij : i=j
      · subst j
        by_cases all : FourCross X Y i
        · exact crossed q e.different i eq wideX wideY all
        · unfold FourCross at all
          push Not at all
          obtain ⟨a,b,ai,bi,np⟩ := all
          have d : Disjoint (X a) (Y b) := by
            apply disjoint_left.mpr
            intro g ga gb
            have gg := mem_inter.mpr ⟨ga,gb⟩
            rw [np] at gg
            exact notMem_empty g gg
          exact InventoryTheorem.Stationary.stationary_noncross_exit q e.different wideX wideY i a b eq ai bi d
      · obtain ⟨t,it,jt⟩ := (by decide : ∀ i j : Agent, ∃ t : Agent, i≠t ∧ j≠t) i j
        let r := Equiv.ofBijective ![i,j,t] (vector_perm i j t ij it jt)
        exact rotating_full_matched_no_stock (rowPrice r v) (q.labelling r) (diff.labelling r) eq.symm
          (fun a => wideX (r a)) (fun a => wideY (r a))
    · exact no_common_exact_pair_impossible q e.different wideX wideY
        (fun i j h => shared ⟨i,j,h⟩)
  · unfold DifferentPartitions at diff
    push Not at diff
    obtain ⟨r,rr⟩ := diff
    exact InventoryTheorem.Partition.quote_partition_exits q e.different r.symm (fun i => by
      simpa only [reorder,r.apply_symm_apply] using congrFun rr (r.symm i)) wideX

end InventoryTheorem.Dispatch
