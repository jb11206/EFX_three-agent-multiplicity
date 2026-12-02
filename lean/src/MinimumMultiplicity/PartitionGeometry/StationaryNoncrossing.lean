import MinimumMultiplicity.PartitionGeometry.NoncrossingClassification
import MinimumMultiplicity.InventoryTheorem.DoubleShadow

namespace InventoryTheorem.Stationary
open AllocationTheory.AllInventory

theorem stationary_noncross_exit {k:Nat} {v:Agent→Fin (k+3)→ℝ}
    {b:Agent→ℝ} {X Y:Agent→Finset (Fin (k+3))} (q:QuotePair v b X Y)
    (ne:X≠Y) (wx:∀i,2≤(X i).card) (wy:∀i,2≤(Y i).card)
    (a i j:Agent) (stay:X a=Y a) (ia:i≠a) (ja:j≠a) (miss:Disjoint (X i) (Y j)) :False:=
  noncross_of_shadow (fun {_ _ _ _} c e i j ij wide iGone jGone iMark jMark=>
    two_unique_attainments_impossible c e i j ij wide iGone jGone iMark jMark)
    q ne wx wy a i j stay ia ja miss
end InventoryTheorem.Stationary
