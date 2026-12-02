import MinimumMultiplicity.AllocationTheory.RotationFourSides
import MinimumMultiplicity.AllocationTheory.RotationTwinForward
import MinimumMultiplicity.AllocationTheory.RotationTwinLevels
import MinimumMultiplicity.AllocationTheory.RotationAffordable

namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => Agent → G → ℝ
local notation "Bills" => Agent → Finset G

private theorem cut_nonempty_erase (S : Finset G) (w : 2 ≤ S.card) {t : G} (ht : t∈S) :
    (S.erase t).Nonempty := by
  apply card_pos.mp
  rw [card_erase_of_mem ht]
  omega

private theorem rotate_cross_flip (X Y : Bills) (h : ExteriorCross X Y) :
    ExteriorCross (reorder Y (Equiv.swap (0:Agent) 1)) (reorder X (Equiv.swap (0:Agent) 1)) := by
  change (Y 0∩X 1).Nonempty ∧ (Y 0∩X 2).Nonempty ∧ (Y 2∩X 1).Nonempty ∧ (Y 2∩X 2).Nonempty
  exact ⟨by simpa only [inter_comm] using h.1,
    by simpa only [inter_comm] using h.2.2.1,
    by simpa only [inter_comm] using h.2.1,
    by simpa only [inter_comm] using h.2.2.2⟩

theorem rotating_sole_full_no_stock (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (diff : DifferentPartitions X Y) (mv : Y 1=X 0)
    (cross : ExteriorCross X Y) (wX : ∀ i, 2≤(X i).card) (wY : ∀ i, 2≤(Y i).card)
    (left : RigidOn v 0 X) (flex : ∃ j, j≠1 ∧ Accepts v 1 Y j) : False := by
  have st := rotation_left_sole_budget v c diff mv cross left flex
  have hd := rotation_left_sole_raw_deficit v c mv cross st (wX 1)
  have nx := nonempty_receipts v c.pos X c.fullX c.fairX
  have ny := nonempty_receipts v c.pos Y c.fullY c.fairY
  have nn i := fun g => (c.pos i g).le
  have aMoves : X 0≠Y 0 := by
    intro eq
    exact (by decide : (1:Agent)≠0) ((receipt_injective v c.pos Y c.fullY c.fairY) (mv.trans eq))
  have cLong : b 2 < val (v 2) (X 1) := by
    apply lt_of_le_of_ne st.third_pays_old_outside
    intro eq
    have sets := c.gen 2 (hd.betaC_exact_X.trans eq)
    exact (by decide : (2:Agent)≠1) ((receipt_injective v c.pos X c.fullX c.fairX) sets)
  obtain ⟨hB,hBmax⟩:=max_physical_head_exists (v 1) (Y 2) (ny 2)
  obtain ⟨t,tm,hBt⟩:=hBmax.1
  let P:Finset G := (Y 2).erase t
  let Q:Finset G := insert t (Y 0)
  have pbound : ∀g∈X 0,val (v 1) ((X 0).erase g)<val (v 1) P := by
    intro g gg
    change val (v 1) ((X 0).erase g) < val (v 1) ((Y 2).erase t)
    rw [hBt]
    exact (rotation_left_sole_own_heads_below_third v c mv cross st (wX 0) hBmax).1 g gg
  have Pnz : P.Nonempty := cut_nonempty_erase (Y 2) (wY 2) tm
  have Qnz : Q.Nonempty := insert_nonempty _ _
  have cpq : FloorTrim.Cut univ (X 0) Q P := by
    simpa only [mv] using (shift_atom_across_cut
      (full_named_cut Y c.fullY 1 2 0 (by decide) (by decide) (by decide)) tm)
  by_cases qpay : ∀ g∈X 0,val (v 1) ((X 0).erase g)≤val (v 1) Q
  · exact strict_bank_double_floor v c 0 1 2 (by decide) (by decide) (by decide)
      (X 0) Q P (X 1) (X 2) st.left_strict_common cpq
      (full_named_cut X c.fullX 0 1 2 (by decide) (by decide) (by decide))
      Qnz Pnz (nx 1) (nx 2)
      (fun g gg => le_min (qpay g gg) (pbound g gg).le)
      (fun g gg => le_min (st.third_alternate 0 g gg) (c.fairX 2 0 g gg))
      (Or.inr aMoves.symm)
  · push Not at qpay
    obtain ⟨g,gg,qlow⟩:=qpay
    have bpq : val (v 1) Q < val (v 1) P := qlow.trans (pbound g gg)
    let Z:Bills := ![X 0,P,Q]
    have zz : Z=namedCut 0 2 1 (X 0) Q P := by funext a; fin_cases a <;> rfl
    have zf : Full Z := zz.symm ▸ namedCut_full 0 2 1
      (by decide) (by decide) (by decide) (X 0) Q P cpq
    have pfresh : P ≠ X 2 := by
      intro eq
      obtain ⟨w,wm⟩:=cross.2.2.1
      have hh := mem_inter.mp wm
      have wp : w∈P := eq.symm ▸ hh.1
      have py : w∈Y 2 := mem_of_mem_erase wp
      exact disjoint_left.mp (full_disjoint Y c.fullY (by decide : (0:Agent)≠2)) hh.2 py
    have cLow : val (v 2) P ≤ b 2 := fresh_own_head_below_row_potential v c.pos 2 Y X
      c.fullY c.fairY (c.max 2) t tm pfresh (fun U uf ue => (c.exclusive U uf ue).symm)
    have tx := named_full_total (v 2) X c.fullX 0 1 2 (by decide) (by decide) (by decide)
    have tz := named_full_total (v 2) Z zf 0 1 2 (by decide) (by decide) (by decide)
    change val (v 2) (X 0)+val (v 2) P+val (v 2) Q=val (v 2) univ at tz
    have cHigh : b 2<val (v 2) Q := by linarith only [tx,tz,hd.betaC_exact_X,cLong,cLow]
    have noX : Z≠X := by
      intro eq
      obtain ⟨w,wm⟩:=cross.1
      have hw := mem_inter.mp wm
      have wz : w∈Z 2 := mem_insert_of_mem hw.2
      exact disjoint_left.mp (full_disjoint X c.fullX (by decide : (1:Agent)≠2)) hw.1
        (congrFun eq 2 ▸ wz)
    have noY : Z≠Y := fun eq => aMoves (congrFun eq 0)
    have Bpaid : Accepts v 1 Z 1 := by
      intro j z hz
      fin_cases j
      · exact (pbound z hz).le
      · exact val_erase_le (v 1) (nn 1) z _ hz
      · exact (val_erase_le (v 1) (nn 1) z Q hz).trans bpq.le
    have Cpaid : Accepts v 2 Z 2 := by
      intro j z hz
      fin_cases j
      · exact (val_erase_le (v 2) (nn 2) z (X 0) hz).trans (st.third_rates_common.trans cHigh).le
      · exact (val_erase_le (v 2) (nn 2) z P hz).trans (cLow.trans cHigh.le)
      · exact val_erase_le (v 2) (nn 2) z _ hz
    exact no_strict_bank_other v c 0 Z zf noX noY st.left_strict_common
      (by intro j h; fin_cases j; exact False.elim (h rfl); exact Bpaid; exact Cpaid)

theorem rotating_twin_full_from_attainer (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (mv : Y 1=X 0) (cross : ExteriorCross X Y)
    (wX : ∀ i, 2≤(X i).card) (left : RigidOn v 0 X) (right : RigidOn v 1 Y)
    (hit : FloorAlternate v 2 X (b 2)) : False := by
  have nx := nonempty_receipts v c.pos X c.fullX c.fairX
  have nn i := fun g => (c.pos i g).le
  have aMoves : X 0≠Y 0 := by
    intro eq
    exact (by decide : (1:Agent)≠0) ((receipt_injective v c.pos Y c.fullY c.fairY) (mv.trans eq))
  obtain ⟨kB,hkB⟩:=max_physical_head_exists (v 1) (X 0) (nx 0)
  obtain ⟨p,pm,pk⟩:=hkB.1
  obtain ⟨lB,hlB⟩:=max_physical_head_exists (v 1) (X 1) (nx 1)
  obtain ⟨u,um,ul⟩:=hlB.1
  have kl : kB<lB := by
    obtain ⟨t,tt,h⟩:=twin_forward_head v c mv cross left right (wX 1) (wX 0) hit p pm
    rw [pk] at h
    exact h.trans_le (hlB.2 t tt)
  let P:Finset G := (X 1).erase u
  let Q:Finset G := insert u (X 2)
  have hky : MaxPhysicalHead (v 1) (Y 1) kB := by simpa only [mv] using hkB
  have bL' := rigid_max_head_above_others v c.pos Y 1 right hky 0 (by decide)
  have bR' := rigid_max_head_above_others v c.pos Y 1 right hky 2 (by decide)
  let Z:Bills := ![X 0,P,Q]
  have hpq:=shift_atom_across_cut (full_named_cut X c.fullX 0 1 2 (by decide) (by decide) (by decide)) um
  have zz : Z=namedCut 0 2 1 (X 0) Q P := by funext a; fin_cases a <;> rfl
  have zf : Full Z := zz.symm ▸ namedCut_full 0 2 1
    (by decide) (by decide) (by decide) (X 0) Q P hpq
  have ty := named_full_total (v 1) Y c.fullY 0 1 2 (by decide) (by decide) (by decide)
  rw [mv] at ty
  have tz:=named_full_total (v 1) Z zf 0 1 2 (by decide) (by decide) (by decide)
  change val (v 1) (X 0)+val (v 1) P+val (v 1) Q=val (v 1) univ at tz
  have bPeq : val (v 1) P=lB := ul
  have bPQ : val (v 1) Q < val (v 1) P := by linarith only [ty,tz,bPeq,kl,bL',bR']
  have Bpaid : Accepts v 1 Z 1 := by
    intro j z hz
    fin_cases j
    · exact (hkB.2 z hz).trans (kl.le.trans_eq bPeq.symm)
    · exact val_erase_le (v 1) (nn 1) z _ hz
    · exact (val_erase_le (v 1) (nn 1) z Q hz).trans bPQ.le
  have cGrow : val (v 2) (X 2) ≤ val (v 2) Q := val_mono (v 2) (nn 2) (subset_insert _ _)
  have Cpaid : Accepts v 2 Z 2 := by
    intro j z hz
    fin_cases j
    · exact (c.fairX 2 0 z hz).trans cGrow
    · exact (val_mono (v 2) (nn 2) (erase_subset_erase z (erase_subset u (X 1)))).trans
        ((c.fairX 2 1 z (mem_erase.mp hz).2).trans cGrow)
    · exact val_erase_le (v 2) (nn 2) z _ hz
  obtain ⟨ka,hka⟩:=max_physical_head_exists (v 0) (X 0) (nx 0)
  obtain ⟨q,qm,kq⟩:=hka.1
  have aL := rigid_max_head_above_others v c.pos X 0 left hka 1 (by decide)
  have aR := rigid_max_head_above_others v c.pos X 0 left hka 2 (by decide)
  have aL' : ka ≤ val (v 0) (Y 0) := by
    have paid := c.fairY 0 1 q (mv.symm ▸ qm)
    simpa only [mv,kq] using paid
  have aKA := max_physical_head_le_whole (v 0) (nn 0) hka
  have qA := (rotating_rigid_holder_quote v c 0 1 2 (by decide) (by decide) (by decide) mv left).2.2
  rw [mv] at qA
  have aBound : ka≤b 0 := qA.symm ▸ le_min aL' aKA
  have aFloor : b 0≤val (v 0) (X 0) := qA.trans_le (min_le_right _ _)
  have xt:=named_full_total (v 0) X c.fullX 0 1 2 (by decide) (by decide) (by decide)
  have yt:=named_full_total (v 0) Y c.fullY 0 1 2 (by decide) (by decide) (by decide)
  rw [mv] at yt
  have aR' : val (v 0) (Y 2) < ka := by linarith only [xt,yt,aL,aR,aL']
  have kNo (j : Agent) (hj : j≠0) : ¬ X 0⊆Z j := by
    intro sub
    obtain ⟨e,em⟩ := nx 0
    exact disjoint_left.mp (full_disjoint Z zf hj.symm) em (sub em)
  have pNo : ¬ Y 0⊆P := by
    intro sub
    obtain ⟨e,ee⟩ := cross.2.2.1
    have h := mem_inter.mp ee
    exact disjoint_left.mp (full_disjoint X c.fullX (by decide : (2:Agent)≠1)) h.1
      (mem_of_mem_erase (sub h.2))
  have qNo : ¬ Y 0⊆Q := by
    intro sub
    have incl : P⊆Y 2 := by
      intro e ee
      have eh := mem_erase.mp ee
      have outK : e∉Y 1 := fun h => disjoint_left.mp
        (full_disjoint X c.fullX (by decide : (1:Agent)≠0)) eh.2 (mv ▸ h)
      have outL' : e∉Y 0 := by
        intro h
        rcases mem_insert.mp (sub h) with ueq|xr
        · exact eh.1 ueq
        · exact disjoint_left.mp (full_disjoint X c.fullX (by decide : (1:Agent)≠2)) eh.2 xr
      obtain ⟨i,hi,_⟩ := c.fullY.2 e (mem_univ _)
      fin_cases i
      · exact False.elim (outL' hi)
      · exact False.elim (outK hi)
      · exact hi
    have mp := val_mono (v 1) (nn 1) incl
    linarith only [mp,bPeq,kl,bR']
  have coGuard (j : Agent) (hj : j≠0) (no : ¬Y 0⊆Z j) :
      ∀ S⊆Z j, AtCoseat X Y (Z 0) S→val (v 0) S≤b 0 := by
    intro S ss hs
    rcases hs with ⟨_,⟨a,rfl⟩⟩|⟨_,⟨a,rfl⟩⟩
    · fin_cases a
      · exact False.elim (kNo j hj ss)
      · exact aL.le.trans aBound
      · exact aR.le.trans aBound
    · fin_cases a
      · exact False.elim (no ss)
      · exact False.elim (kNo j hj (mv ▸ ss))
      · exact aR'.le.trans aBound
  have fair := paid_full_of_weak_bank_with_affordable_coseats v c 0 1 2
    (by decide) (by decide) (by decide) zf aFloor aMoves Bpaid Cpaid
    (coGuard 1 (by decide) pNo) (coGuard 2 (by decide) qNo)
  have noX : Z≠X := by
    intro eq
    have e : (X 1).erase u=X 1 := congrFun eq 1
    have impossible : u∈(X 1).erase u := e.symm ▸ um
    exact (notMem_erase u (X 1)) impossible
  have noY : Z≠Y := fun eq => aMoves (congrFun eq 0)
  exact no_complete_other v c Z zf noX noY fair

theorem rotating_full_matched_no_stock (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (diff : DifferentPartitions X Y) (mv : Y 1=X 0)
    (wX : ∀ i, 2≤(X i).card) (wY : ∀ i, 2≤(Y i).card) : False := by
  have none (S T : Finset G) (h : ¬(S∩T).Nonempty) : Disjoint S T :=
    disjoint_left.mpr (fun z hz ht => h ⟨z,mem_inter.mpr ⟨hz,ht⟩⟩)
  have cross : ExteriorCross X Y := by
    by_cases h0 : (X 1∩Y 0).Nonempty
    · by_cases h1 : (X 1∩Y 2).Nonempty
      · by_cases h2 : (X 2∩Y 0).Nonempty
        · by_cases h3 : (X 2∩Y 2).Nonempty
          · exact ⟨h0,h1,h2,h3⟩
          · exact False.elim (rotating_noncrossing_impossible v c diff mv (Or.inr (Or.inr (Or.inr (none _ _ h3)))))
        · exact False.elim (rotating_noncrossing_impossible v c diff mv (Or.inr (Or.inr (Or.inl (none _ _ h2)))))
      · exact False.elim (rotating_noncrossing_impossible v c diff mv (Or.inr (Or.inl (none _ _ h1))))
    · exact False.elim (rotating_noncrossing_impossible v c diff mv (Or.inl (none _ _ h0)))
  let r : Equiv.Perm Agent := Equiv.swap 0 1
  let w := rowPrice r v
  have cc := c.flip.labelling r
  have nextDiff := diff.flip.labelling r
  have nextMv : reorder X r 1=reorder Y r 0 := mv.symm
  have nextCross : ExteriorCross (reorder Y r) (reorder X r) := rotate_cross_flip X Y cross
  have wx' : ∀ i, 2≤(reorder Y r i).card := fun i=>wY (r i)
  have wy' : ∀ i, 2≤(reorder X r i).card := fun i=>wX (r i)
  by_cases l : RigidOn v 0 X
  · by_cases rr : RigidOn v 1 Y
    · rcases c.matched 2 with m|m
      · exact rotating_twin_full_from_attainer v c mv cross wX l rr m
      · have ll : RigidOn w 0 (reorder Y r) := (rigid_rotate_iff v r Y 0).mpr rr
        have lr : RigidOn w 1 (reorder X r) := (rigid_rotate_iff v r X 1).mpr l
        have ma : FloorAlternate w 2 (reorder Y r) ((b∘r) 2) := row_alternate_relabel v r 2 Y _ m
        exact rotating_twin_full_from_attainer w cc nextMv nextCross wx' ll lr ma
    · have h : ∃ j,j≠1 ∧ Accepts v 1 Y j := by unfold RigidOn at rr; push Not at rr; exact rr
      exact rotating_sole_full_no_stock v c diff mv cross wX wY l h
  · have rr := (rotating_at_least_one_rigid v c diff mv).resolve_left l
    have ll : RigidOn w 0 (reorder Y r) := (rigid_rotate_iff v r Y 0).mpr rr
    have h : ¬ RigidOn w 1 (reorder X r) := fun ok => l ((rigid_rotate_iff v r X 1).mp ok)
    have ff : ∃ j,j≠1 ∧ Accepts w 1 (reorder X r) j := by unfold RigidOn at h; push Not at h; exact h
    exact rotating_sole_full_no_stock w cc nextDiff nextMv nextCross wx' wy' ll ff

end AllocationTheory.AllInventory
