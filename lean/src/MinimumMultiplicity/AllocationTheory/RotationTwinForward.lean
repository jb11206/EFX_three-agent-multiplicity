import MinimumMultiplicity.AllocationTheory.RotationTwinFloor
namespace AllocationTheory.AllInventory
open Finset
variable {k:Nat}
local notation "G" => Fin (k+3)
local notation "Bills" => Agent→Finset G
local notation "Market" => Agent→G→ℝ

theorem shift_atom_across_cut {F D E:Finset G}(c:FloorTrim.Cut univ F D E) {q:G}(hq:q∈D):
    FloorTrim.Cut univ F (insert q E) (D.erase q):=by
  constructor
  · exact disjoint_left.mpr fun g hF hd=> (mem_insert.mp hd).elim
      (fun e=>disjoint_left.mp c.fd hF (e.symm ▸ hq)) (disjoint_left.mp c.fe hF)
  · exact c.fd.mono_right (erase_subset _ _)
  · refine disjoint_left.mpr fun g ge hd=>?_
    rcases mem_insert.mp ge with eq|inE
    · exact (mem_erase.mp hd).1 eq
    · exact disjoint_left.mp c.de (mem_erase.mp hd).2 inE
  · rw [←c.full]
    ext g
    by_cases h:g=q
    · subst g;simp [hq]
    · simp [h,or_comm,or_left_comm,or_assoc]

theorem twin_forward_head (v:Market){b:Agent→ℝ}{X Y:Bills}
    (c:QuotePair v b X Y)(mv:Y 1=X 0)(cross:ExteriorCross X Y)
    (left:RigidOn v 0 X)(right:RigidOn v 1 Y)(wide:2≤(X 1).card)(bank:2≤(X 0).card)
    (hit:FloorAlternate v 2 X (b 2))(u:G)(um:u∈X 0):
    ∃t∈X 1,val (v 1) ((X 0).erase u)<val (v 1) ((X 1).erase t):=by
  by_contra! cap
  have nz:=nonempty_receipts v c.pos X c.fullX c.fairX
  obtain ⟨hb,mB⟩:=max_physical_head_exists (v 1) (X 0) (nz 0)
  obtain ⟨q,hq,eq⟩:=mB.1
  have m:MaxPhysicalHead (v 1) (X 0) (val (v 1) ((X 0).erase q)):=eq.symm ▸ mB
  let D:Finset G:=insert q (X 2);let E:Finset G:=(X 0).erase q
  have cut:FloorTrim.Cut univ (X 1) D E:=shift_atom_across_cut (full_named_cut X c.fullX 1 0 2 (by decide) (by decide) (by decide)) hq
  have d0:D.Nonempty:=insert_nonempty ..
  have e0:E.Nonempty:=by apply card_pos.mp;change 0<((X 0).erase q).card;rw [card_erase_of_mem hq];omega
  obtain ⟨z,mz⟩:=max_physical_head_exists (v 1) (X 1) (nz 1)
  have pay:∀t∈X 1,val (v 1) ((X 1).erase t)≤val (v 1) E:=fun t ht=>(cap t ht).trans (m.2 u um)
  have cheap:val (v 1) D<z:=by
    by_contra! no
    exact twin_no_raw_cut v c mv cross left right wide hit D E d0 e0 cut
      (fun g hg=>le_min ((mz.2 g hg).trans no) (pay g hg))
  have zE:z≤val (v 1) E:=by obtain ⟨g,gg,e⟩:=mz.1;rw [←e];exact pay g gg
  have qb:q∉X 2:=fun h=>disjoint_left.mp (full_disjoint X c.fullX (by decide:(0:Agent)≠2)) hq h
  obtain ⟨h0,m0⟩:=max_physical_head_exists (v 0) (X 0) (nz 0)
  obtain ⟨a,ma,aid⟩:=m0.1
  have hh:MaxPhysicalHead (v 0) (X 0) (val (v 0) ((X 0).erase a)):=aid.symm ▸ m0
  have ca:Cheapest (v 0) (X 0) a:=⟨ma,min_atom_of_max_head _ _ _ ma hh⟩
  obtain ⟨_,p,hp,growth⟩:=twin_physical_minimum_sandwich v c mv cross left right wide hit a ca
  have rich:h0<val (v 0) D:=by
    change h0<val (v 0) (insert q (X 2));rw [val_insert (v 0) q _ qb]
    have s:=val_erase_le (v 0) (fun g=>(c.pos 0 g).le) p _ hp
    linarith only [s,ca.2 q hq,aid,growth]
  have fd:=namedCut_full 2 0 1 (by decide) (by decide) (by decide) (X 1) D E cut
  let Z:Bills:=![D,E,X 1]
  have ze:Z=namedCut 2 0 1 (X 1) D E:=by funext i;fin_cases i <;>rfl
  have zf:Full Z:=ze.symm ▸ fd
  have primary:=twin_cash_on_attaining_board v c mv cross left right wide hit
  have money:b 2<val (v 2) (Z 2):=primary.exactB.trans_lt primary.senderStrict
  have pNe : X 1≠X 2:=fun e=>(by decide:(1:Agent)≠2) ((receipt_injective v c.pos X c.fullX c.fairX) e)
  have oNe : X 1≠Y 2:=((crossing_moving_others_unique v c mv cross).1 2).symm
  have nn i:=fun g=>(c.pos i g).le
  have ar:val (v 0) (X 2)≤val (v 0) D:=val_mono _ (nn 0) (subset_insert _ _)
  have aok:Accepts v 0 Z 0:=by
    intro j g hg;fin_cases j
    · exact val_erase_le _ (nn 0) _ _ hg
    · exact (val_erase_le _ (nn 0) _ _ hg).trans ((m0.2 q hq).trans rich.le)
    · exact (twin_rigid_cross_head v c mv cross left right wide hit g hg).le.trans ar
  have bok:Accepts v 1 Z 1:=by
    intro j g hg;fin_cases j
    · exact (val_erase_le _ (nn 1) _ _ hg).trans (cheap.le.trans zE)
    · exact val_erase_le _ (nn 1) _ _ hg
    · exact pay g hg
  exact no_strict_bank_other v c 2 Z zf (fun e=>pNe (congrFun e 2)) (fun e=>oNe (congrFun e 2)) money
    (by intro j h;fin_cases j;exact aok;exact bok;exact False.elim (h rfl))
end AllocationTheory.AllInventory
