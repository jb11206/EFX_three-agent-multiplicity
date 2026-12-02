import MinimumMultiplicity.AllocationTheory.RotationFourSides
import MinimumMultiplicity.AllocationTheory.ChartStationaryOrigins
import MinimumMultiplicity.AllocationTheory.MovingMarkCash
namespace AllocationTheory.AllInventory
open Finset
variable {k:Nat}
local notation "G" => Fin (k+3)
local notation "Bills" => Agent→Finset G
local notation "Market" => Agent→G→ℝ
noncomputable abbrev leafSenderHolder : Equiv.Perm Agent:=Equiv.ofBijective ![1,2,0] (by decide)

theorem twin_cash_on_attaining_board (v:Market){b:Agent→ℝ}{X Y:Bills}
    (c:QuotePair v b X Y)(mv:Y 1=X 0)(cross:ExteriorCross X Y)
    (left:RigidOn v 0 X)(right:RigidOn v 1 Y)(wide:2≤(X 1).card)
    (hit:FloorAlternate v 2 X (b 2)) :
    ActualDoublePathCash (rowPrice leafSenderHolder v) (X 1) (X 2) (X 0) (b 1) (b 2):=by
  let r:=leafSenderHolder
  let w:=rowPrice r v
  let U:=reorder X r;let V:=reorder Y r;let d:=b ∘ r
  let p:QuotePair w d U V:=c.labelling r
  obtain ⟨leaves,peers⟩:=crossing_moving_others_unique v c mv cross
  obtain ⟨g,forbid,_⟩:=rotating_rigid_holder_quote v c.flip 1 0 2 (by decide) (by decide) (by decide) mv.symm right
  have ha:FloorAlternate v 1 X (b 1):=⟨0,by decide,g⟩
  have lay:(![X 1,X 2,X 0]:Bills)=U:=by funext a;fin_cases a <;>rfl
  have stock:ExhaustivePair w (![X 1,X 2,X 0]:Bills) V:=by
    rw [lay];refine ⟨p.fullX,p.fairX,p.fullY,p.fairY,?_,p.exclusive⟩
    intro e;exact leaves (r 0) (congrFun e 0).symm
  have ah:AttainsQuote w 0 (![X 1,X 2,X 0]:Bills) (b 1):=by
    rw [lay];exact quote_floor_attains w p 0 (row_alternate_relabel v r 0 X (b 1) ha)
  have th:AttainsQuote w 1 (![X 1,X 2,X 0]:Bills) (b 2):=by
    rw [lay];exact quote_floor_attains w p 1 (row_alternate_relabel v r 1 X (b 2) hit)
  have no:¬Accepts w 0 (![X 1,X 2,X 0]:Bills) 1:=by
    rw [lay];exact fun e=>forbid ((rigid_accepts_row_rename v r X 0 1).mp e)
  have rig:RigidOn w 2 (![X 1,X 2,X 0]:Bills):=by
    rw [lay];exact (rigid_rotate_iff v r X 2).mpr left
  exact actual_double_path_cash w p.pos (p.gen 1)
    ((row_zero_is_maximal w (b 1)).mp (p.max 0)) (p.max 1) (X 1) (X 2) (X 0) V stock
    (fun i=>leaves (r i)) (fun i=>peers (r i)) wide ah th no rig

theorem twin_third_both_under (v:Market){b:Agent→ℝ}{X Y:Bills}
    (c:QuotePair v b X Y)(mv:Y 1=X 0)(cross:ExteriorCross X Y)
    (left:RigidOn v 0 X)(right:RigidOn v 1 Y):
    val (v 2) (X 2)≤b 2 ∧ val (v 2) (Y 2)≤b 2:=by
  have n:=((crossing_moving_others_unique v c mv cross).2 2).symm
  have x:Accepts v 1 X 0:=(rotating_rigid_holder_quote v c.flip 1 0 2
    (by decide) (by decide) (by decide) mv.symm right).1.1
  have y:Accepts v 0 Y 1:=(rotating_rigid_holder_quote v c 0 1 2
    (by decide) (by decide) (by decide) mv left).1.1
  exact ⟨one_alt_with_rigid_divider_blocks_strict_bank v c 2 0 1 (by decide)
    (by decide) (by decide) n x left,one_alt_with_rigid_divider_blocks_strict_bank v c.flip
    2 1 0 (by decide) (by decide) (by decide) n.symm y right⟩
end AllocationTheory.AllInventory
