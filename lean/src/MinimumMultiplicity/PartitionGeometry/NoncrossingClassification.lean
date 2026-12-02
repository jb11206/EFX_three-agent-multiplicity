import MinimumMultiplicity.PartitionGeometry.StationaryNoncross
import MinimumMultiplicity.StationaryInterpolation

namespace InventoryTheorem.Stationary
open AllocationTheory AllocationTheory.AllInventory
variable {k:Nat}

def DoubleShadowAt (k:Nat):Prop :=
  ∀ {v:Agent→Fin (k+3)→ℝ}{b:Agent→ℝ}{X Y:Agent→Finset (Fin (k+3))},
    QuotePair v b X Y → X≠Y → ∀i j:Agent,i≠j → (∀a,2≤(X a).card) →
    (∀a,X i≠Y a) → (∀a,X j≠Y a) →
    FloorAlternate v i X (b i) → FloorAlternate v j X (b j) → False

theorem paid_interpolation : ManyAligned k := fun v K P Q D pos _ _ many old =>
  StationaryInterpolation.aligned_many (fun a g=>(pos a g).le) K P Q D many old

theorem local_shadow (h:DoubleShadowAt k) : NoDoubleUnique k :=by
  intro v b X Y c miss1 miss2 wK wP wQ a b2
  apply h c (fun e=>miss1 1 (congrFun e 1).symm) 1 2 (by decide) _
    (fun j=>(miss1 j).symm) (fun j=>(miss2 j).symm) a b2
  intro i;fin_cases i
  · exact wK
  · exact wP
  · exact wQ

theorem noncross_of_shadow (h:DoubleShadowAt k) {v:Agent→Fin (k+3)→ℝ}
    {b:Agent→ℝ} {X Y:Agent→Finset (Fin (k+3))} (c:QuotePair v b X Y)
    (ne:X≠Y) (wx:∀i,2≤(X i).card) (wy:∀i,2≤(Y i).card)
    (a i j:Agent) (stay:X a=Y a) (ia:i≠a) (ja:j≠a) (miss:Disjoint (X i) (Y j)) : False :=
  noncross_exit (local_shadow h) paid_interpolation c ne wx wy a i j stay ia ja miss

end InventoryTheorem.Stationary
