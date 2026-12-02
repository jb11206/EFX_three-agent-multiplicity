import MinimumMultiplicity.AllocationTheory.RotationTwinCash
namespace AllocationTheory.AllInventory
open Finset
variable {k:Nat}
local notation "G" => Fin (k+3)
local notation "Bills" => Agent→Finset G
local notation "Market" => Agent→G→ℝ
theorem twin_high_banks (v:Market){b:Agent→ℝ}{X Y:Bills}
    (c:QuotePair v b X Y)(mv:Y 1=X 0)(cross:ExteriorCross X Y)
    (left:RigidOn v 0 X)(right:RigidOn v 1 Y)(wide:2≤(X 1).card)(wide':2≤(Y 0).card) :
    val (v 2) (X 2)≤b 2 ∧ val (v 2) (Y 2)≤b 2 ∧
    b 2<val (v 2) (X 1) ∧ b 2<val (v 2) (Y 0) :=by
  obtain ⟨ox,oy⟩:=twin_third_both_under v c mv cross left right
  have x:=named_full_total (v 2) X c.fullX 0 1 2 (by decide) (by decide) (by decide)
  have y:=named_full_total (v 2) Y c.fullY 0 1 2 (by decide) (by decide) (by decide)
  rw [mv] at y
  refine ⟨ox,oy,?_⟩
  rcases c.matched 2 with m|m
  · have cash:=twin_cash_on_attaining_board v c mv cross left right wide m
    have eq:b 2=val (v 2) (X 2):=cash.exactB
    have lt:val (v 2) (X 2)<val (v 2) (X 1):=cash.senderStrict
    constructor <;>linarith [x,y]
  · let r:=Equiv.swap (0:Agent) 1
    let w:=rowPrice r v
    have cc:=c.flip.labelling r
    have m':FloorAlternate w 2 (reorder Y r) (b 2):=row_alternate_relabel v r 2 Y (b 2) m
    have cr:ExteriorCross (reorder Y r) (reorder X r):=by
      change (Y 0∩X 1).Nonempty ∧ (Y 0∩X 2).Nonempty ∧ (Y 2∩X 1).Nonempty ∧ (Y 2∩X 2).Nonempty
      exact ⟨by simpa only [inter_comm] using cross.1,by simpa only [inter_comm] using cross.2.2.1,
        by simpa only [inter_comm] using cross.2.1,by simpa only [inter_comm] using cross.2.2.2⟩
    have cash:=twin_cash_on_attaining_board w cc (show reorder X r 1=reorder Y r 0 from mv.symm)
      cr ((rigid_rotate_iff v r Y 0).mpr right) ((rigid_rotate_iff v r X 1).mpr left) wide' m'
    have eq:b 2=val (v 2) (Y 2):=cash.exactB
    have lt:val (v 2) (Y 2)<val (v 2) (Y 0):=cash.senderStrict
    constructor <;>linarith [x,y]
end AllocationTheory.AllInventory
