import MinimumMultiplicity.ExteriorGeometry.MixedBank

namespace AllocationTheory.AllInventory.MixedOne
open Finset
variable {k:Nat}
local notation "G" => Fin (k+3)
local notation "V" => Agent→G→ℝ
local notation "B" => Agent→Finset G

theorem smaller_attainers (v:V) {b:Agent→ℝ} (Q K P:Finset G) (x:G)
    (qx:x∉Q) (px:x∉P) (kx:x∉K) (qp:Q≠P) (pk:P≠K) (qk:Q≠K)
    (l1:Layout Q K P x) (l2:Layout P K Q x)
    (c:QuotePair v b (first Q K P x) (last Q K P x))
    (small0:FloorAlternate v 0 (first Q K P x) (b 0))
    (small2:FloorAlternate v 2 (last Q K P x) (b 2))
    (notBig0:¬FloorAlternate v 0 (last Q K P x) (b 0))
    (notBig2:¬FloorAlternate v 2 (first Q K P x) (b 2)) : False := by
  rcases bank_grant v Q K P x qx px pk qk c with grant|grant
  · exact Cup.impossible ⟨qx,px,kx,qp,c,small0,small2,notBig0,notBig2,grant⟩ l1
  let r : Equiv.Perm Agent:=Equiv.ofBijective ![2,1,0] (by decide)
  let X:=first Q K P x;let Y:=last Q K P x
  let w:=rowPrice r v;let d:=b ∘ r
  have eqX:reorder Y r=first P K Q x:=by funext j;fin_cases j <;>rfl
  have eqY:reorder X r=last P K Q x:=by funext j;fin_cases j <;>rfl
  have z:Cup w d P K Q x:=by
    refine ⟨px,qx,kx,qp.symm,?_,?_,?_,?_,?_,?_⟩
    · rw [←eqX,←eqY];exact c.flip.labelling r
    · rw [←eqX];exact row_alternate_relabel v r 0 Y _ small2
    · rw [←eqY];exact row_alternate_relabel v r 2 X _ small0
    · rw [←eqY];exact fun fa=>notBig2 ((alternate_names_iff v r 0 X _).mp fa)
    · rw [←eqX];exact fun fa=>notBig0 ((alternate_names_iff v r 2 Y _).mp fa)
    · rw [←eqX];exact (accepts_reorder v 1 Y r 2).mpr grant
  exact z.impossible l2

end AllocationTheory.AllInventory.MixedOne
