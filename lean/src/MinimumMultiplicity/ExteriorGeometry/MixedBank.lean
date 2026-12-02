import MinimumMultiplicity.ExteriorGeometry.MixedCross

namespace AllocationTheory.AllInventory.MixedOne
open Finset
variable {k:Nat}
local notation "G" => Fin (k+3)
local notation "V" => Agent→G→ℝ
local notation "B" => Agent→Finset G

theorem bank_grant (v:V) {b:Agent→ℝ} (Q K P:Finset G) (x:G)
    (qx:x∉Q) (px:x∉P) (pk:P≠K) (qk:Q≠K)
    (c:QuotePair v b (first Q K P x) (last Q K P x)) :
    Accepts v 1 (first Q K P x) 2 ∨ Accepts v 1 (last Q K P x) 0 := by
  let X:=first Q K P x;let Y:=last Q K P x
  have keepP:val (v 1) P<val (v 1) K:=by
    have bill:=c.fairX 1 2 x (mem_insert_self ..)
    change val (v 1) ((insert x P).erase x)≤val (v 1) K at bill
    rw [erase_insert px] at bill
    exact lt_of_le_of_ne bill (fun eq=>pk (c.gen 1 eq))
  have keepQ:val (v 1) Q<val (v 1) K:=by
    have bill:=c.fairY 1 0 x (mem_insert_self ..)
    change val (v 1) ((insert x Q).erase x)≤val (v 1) K at bill
    rw [erase_insert qx] at bill
    exact lt_of_le_of_ne bill (fun eq=>qk (c.gen 1 eq))
  have grows (S:Finset G) (root:x∉S):val (v 1) S<val (v 1) (insert x S):=by
    rw [val_insert _ _ _ root];linarith [c.pos 1 x]
  have budgetP:val (v 1) P<b 1:=by
    rcases row_one_outsider_price_cap v c.pos 1 2 0 (by decide) (by decide) (by decide) X c.fullX (c.max 1) (c.fairX 0) with z|z
    · exact keepP.trans_le z
    · exact (grows P px).trans_le z
  have budgetQ:val (v 1) Q<b 1:=by
    rcases row_one_outsider_price_cap v c.pos 1 0 2 (by decide) (by decide) (by decide) Y c.fullY (c.max 1) (c.fairY 2) with z|z
    · exact keepQ.trans_le z
    · exact (grows Q qx).trans_le z
  rcases c.matched 1 with ⟨j,jn,ok,_,pay⟩|⟨j,jn,ok,_,pay⟩
  · fin_cases j
    · exact (budgetQ.not_ge pay).elim
    · contradiction
    · left;exact ok
  · fin_cases j
    · right;exact ok
    · contradiction
    · exact (budgetP.not_ge pay).elim

theorem alternate_names_iff (v:V) (r:Equiv.Perm Agent) (i:Agent) (X:B) (b:ℝ) :
    FloorAlternate (rowPrice r v) i (reorder X r) b ↔ FloorAlternate v (r i) X b := by
  refine ⟨?_,row_alternate_relabel v r i X b⟩
  rintro ⟨j,jn,ok,lo,alt⟩
  exact ⟨r j,fun h=>jn (r.injective h),(accepts_reorder v (r i) X r j).mp ok,lo,alt⟩

end AllocationTheory.AllInventory.MixedOne
