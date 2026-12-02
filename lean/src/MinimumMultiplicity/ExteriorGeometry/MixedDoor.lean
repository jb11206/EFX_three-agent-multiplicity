import MinimumMultiplicity.ExteriorGeometry.MixedSmaller
import MinimumMultiplicity.ExteriorGeometry.MixedLayout

namespace AllocationTheory.AllInventory.MixedOne
open Finset
variable {k:Nat}
local notation "G" => Fin (k+3)
local notation "V" => Agent→G→ℝ
local notation "B" => Agent→Finset G

theorem one_transfer (v:V) {b:Agent→ℝ} (K P Q:Finset G) (x:G)
    (qx:x∉Q) (px:x∉P) (kx:x∉K) (qp:Q≠P) (pk:P≠K) (qk:Q≠K)
    (l1:Layout Q K P x) (l2:Layout P K Q x)
    (c:QuotePair v b (X K P Q x) (Y K P Q x))
    (nx:¬(FloorAlternate v 1 (X K P Q x) (b 1) ∧ FloorAlternate v 2 (X K P Q x) (b 2)))
    (ny:¬(FloorAlternate v 1 (Y K P Q x) (b 1) ∧ FloorAlternate v 2 (Y K P Q x) (b 2))) : False := by
  rcases opposite_actual_origins v c nx ny with ⟨max1,max2⟩|⟨max1,max2⟩
  · exact larger_attainers v K P Q x px qx kx qp.symm c max1 max2
  let r : Equiv.Perm Agent:=Equiv.ofBijective ![2,0,1] (by decide)
  let w:=rowPrice r v;let d:=b ∘ r
  let XX:=X K P Q x;let YY:=Y K P Q x
  have eqX:reorder XX r=first Q K P x:=by funext j;fin_cases j <;>rfl
  have eqY:reorder YY r=last Q K P x:=by funext j;fin_cases j <;>rfl
  refine smaller_attainers w (b:=d) Q K P x qx px kx qp pk qk l1 l2 ?_ ?_ ?_ ?_ ?_
  · rw [←eqX,←eqY];exact c.labelling r
  · rw [←eqX];exact row_alternate_relabel v r 0 XX _ max2
  · rw [←eqY];exact row_alternate_relabel v r 2 YY _ max1
  · rw [←eqY];exact fun fa=>ny ⟨max1,(alternate_names_iff v r 0 YY _).mp fa⟩
  · rw [←eqX];exact fun fa=>nx ⟨(alternate_names_iff v r 2 XX _).mp fa,max2⟩

end AllocationTheory.AllInventory.MixedOne
