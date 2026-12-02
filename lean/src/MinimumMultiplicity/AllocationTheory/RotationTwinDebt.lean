import MinimumMultiplicity.AllocationTheory.RotationTwinCash
namespace AllocationTheory.AllInventory
open Finset
variable {k:Nat}
local notation "G" => Fin (k+3)
local notation "Bills" => Agent→Finset G
local notation "Market" => Agent→G→ℝ

theorem twin_physical_minimum_sandwich (v:Market){b:Agent→ℝ}{X Y:Bills}
    (c:QuotePair v b X Y)(mv:Y 1=X 0)(cross:ExteriorCross X Y)
    (left:RigidOn v 0 X)(right:RigidOn v 1 Y)(wide:2≤(X 1).card)
    (hit:FloorAlternate v 2 X (b 2))(q:G)(qm:Cheapest (v 0) (X 0) q):
    (∀x∈X 1,val (v 0) ((X 1).erase x)+v 0 q≤val (v 0) ((X 0).erase q)) ∧
    ∃p∈X 2,val (v 0) ((X 0).erase q)<val (v 0) ((X 2).erase p)+v 0 q:=by
  let r:=leafSenderHolder
  let w:=rowPrice r v
  let U:=reorder X r;let V:=reorder Y r;let d:=b∘r
  let cc:QuotePair w d U V:=c.labelling r
  have lay:(![X 1,X 2,X 0]:Bills)=U:=by funext a;fin_cases a <;>rfl
  have missed:∀a,V a≠X 1:=fun a=>(crossing_moving_others_unique v c mv cross).1 (r a)
  have old:ExhaustivePair w (![X 1,X 2,X 0]:Bills) V:=by
    rw [lay];refine ⟨cc.fullX,cc.fairX,cc.fullY,cc.fairY,?_,cc.exclusive⟩
    intro e;exact missed 0 (congrFun e 0).symm
  have rig:RigidOn w 2 (![X 1,X 2,X 0]:Bills):=by
    rw [lay];exact (rigid_rotate_iff v r X 2).mpr left
  obtain ⟨g,blocked,meet⟩:=rotating_rigid_holder_quote v c.flip 1 0 2
    (by decide) (by decide) (by decide) mv.symm right
  have less:=nonaccepted_below_accepted_pair v X 1 0 2 (c.fairX 1) g.1 blocked
  have cheap:val (v 1) (X 2)<b 1:=by rw [meet];exact less
  have cash:=twin_cash_on_attaining_board v c mv cross left right wide hit
  obtain ⟨q0,mem,best,_,lower⟩:=cash.rigidMin
  have atMost:=min_atom_of_max_head (v 0) (X 0) q0 mem best q qm.1
  have id:q=q0:=by
    by_contra no
    exact distinct_atom_price (v 0) (c.gen 0) q q0 no (le_antisymm (qm.2 q0 mem) atMost)
  subst q0
  obtain ⟨h,m⟩:=max_physical_head_exists (v 0) (X 2) (nonempty_receipts v c.pos X c.fullX c.fairX 2)
  obtain ⟨p,hp,pe⟩:=m.1
  have ma:MaxPhysicalHead (v 0) (X 2) (val (v 0) ((X 2).erase p)):=pe.symm ▸ m
  exact ⟨lower,p,hp,crossed_rigid_fee_from_donation w cc.pos ((row_zero_is_maximal w (b 1)).mp (cc.max 0))
    (X 1) (X 2) (X 0) V old missed g.2.1 cheap rig q qm.1 best ma⟩
end AllocationTheory.AllInventory
