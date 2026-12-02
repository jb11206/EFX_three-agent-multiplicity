import MinimumMultiplicity.AllocationTheory.RotationTwinDebt
namespace AllocationTheory.AllInventory
open Finset
variable {k:Nat}
local notation "G" => Fin (k+3)
local notation "Bills" => Agent→Finset G
local notation "Market" => Agent→G→ℝ

theorem twin_rigid_cross_head (v:Market){b:Agent→ℝ}{X Y:Bills}
    (c:QuotePair v b X Y)(mv:Y 1=X 0)(cross:ExteriorCross X Y)
    (left:RigidOn v 0 X)(right:RigidOn v 1 Y)(wide:2≤(X 1).card)
    (hit:FloorAlternate v 2 X (b 2)) : ∀z∈X 1,val (v 0) ((X 1).erase z)<val (v 0) (X 2):=by
  obtain ⟨H,m⟩:=max_physical_head_exists (v 0) (X 0) (nonempty_receipts v c.pos X c.fullX c.fairX 0)
  obtain ⟨q,hq,eq⟩:=m.1
  have hh:MaxPhysicalHead (v 0) (X 0) (val (v 0) ((X 0).erase q)):=eq.symm ▸ m
  have ch:Cheapest (v 0) (X 0) q:=⟨hq,min_atom_of_max_head _ _ _ hq hh⟩
  obtain ⟨under,p,hp,above⟩:=twin_physical_minimum_sandwich v c mv cross left right wide hit q ch
  intro z hz
  have t:=val_erase_le (v 0) (fun g=>(c.pos 0 g).le) p _ hp
  linarith only [under z hz,above,t]

theorem twin_no_raw_cut (v:Market){b:Agent→ℝ}{X Y:Bills}
    (c:QuotePair v b X Y)(mv:Y 1=X 0)(cross:ExteriorCross X Y)
    (left:RigidOn v 0 X)(right:RigidOn v 1 Y)(wide:2≤(X 1).card)
    (hit:FloorAlternate v 2 X (b 2))(D E:Finset G)(d0:D.Nonempty)(e0:E.Nonempty)
    (cut:FloorTrim.Cut univ (X 1) D E)
    (fees:∀g∈X 1,val (v 1) ((X 1).erase g)≤min (val (v 1) D) (val (v 1) E)):False:=by
  have cash:=twin_cash_on_attaining_board v c mv cross left right wide hit
  have eq:b 2=val (v 2) (X 2):=cash.exactB
  have high:b 2<val (v 2) (X 1):=eq.trans_lt cash.senderStrict
  have gains:=twin_rigid_cross_head v c mv cross left right wide hit
  have fee0:∀g∈X 1,val (v 0) ((X 1).erase g)≤min (val (v 0) (X 0)) (val (v 0) (X 2)):=
    fun g hg=>le_min (c.fairX 0 1 g hg) (gains g hg).le
  have nz:=nonempty_receipts v c.pos X c.fullX c.fairX
  exact strict_bank_double_floor v c 2 1 0 (by decide) (by decide) (by decide)
    (X 1) D E (X 0) (X 2) high cut (full_named_cut X c.fullX 1 0 2 (by decide) (by decide) (by decide))
    d0 e0 (nz 0) (nz 2) fees fee0 (Or.inl (fun eq=>(by decide:(2:Agent)≠1) ((receipt_injective v c.pos X c.fullX c.fairX) eq)))
end AllocationTheory.AllInventory
