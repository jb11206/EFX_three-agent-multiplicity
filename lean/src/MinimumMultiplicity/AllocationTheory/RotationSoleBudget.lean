import MinimumMultiplicity.AllocationTheory.RotationBothRigid
import MinimumMultiplicity.AllocationTheory.ChartMarkerDouble

namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

theorem one_alt_with_rigid_divider_blocks_strict_bank (v : Price) {b : Agent → ℝ}
    {X Y : Bills} (c : QuotePair v b X Y) (i j o : Agent)
    (ij : i≠j) (io : i≠o) (jo : j≠o)
    (movement : X i≠Y i) (chooser : Accepts v o X j)
    (rigid : RigidOn v j X) : val (v i) (X i)≤b i := by
  by_contra! hi
  have nX := nonempty_receipts v c.pos X c.fullX c.fairX
  obtain ⟨H,mF⟩ := max_physical_head_exists (v j) (X i) (nX i)
  obtain ⟨Hg,mD⟩ := max_physical_head_exists (v j) (X j) (nX j)
  obtain ⟨g,gg,price⟩ := mD.1
  have expensive := rigid_max_head_above_others v c.pos X j rigid mD i ij
  have heads := max_physical_head_le_whole (v j) (fun u=>(c.pos j u).le) mF
  have rem : ((X j).erase g).Nonempty := by
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no,val_empty] at price
    linarith [val_nonneg (v j) (fun u=>(c.pos j u).le) (X i)]
  have lt := strict_unique_bank_forbids_dear_divider_head v c i j o ij io jo movement hi chooser
    (rigid o jo.symm) g gg rem mF
  linarith

structure LeftSoleBudget (v : Price) (b : Agent → ℝ) (X Y : Bills) : Prop where
  left_at_other : Accepts v 0 Y 1
  right_at_third : Accepts v 1 Y 2
  rigid_third : RigidOn v 2 Y
  left_exact_own : val (v 0) (Y 0)=b 0
  left_strict_common : b 0<val (v 0) (X 0)
  third_strict : b 2<val (v 2) (Y 2)
  third_rates_common : val (v 2) (X 0)<b 2
  third_rates_first : val (v 2) (Y 0)<b 2
  third_pays_old_outside : b 2≤val (v 2) (X 1)
  third_pays_old_own : b 2≤val (v 2) (X 2)
  third_alternate : Accepts v 2 X 1
  peer_rejects_third : ¬Accepts v 1 X 2
  right_quote_cap : b 1≤val (v 1) (X 0)

theorem rotation_left_sole_budget (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (diff : DifferentPartitions X Y)
    (move : Y 1=X 0) (cross : ExteriorCross X Y)
    (oldRigid : RigidOn v 0 X) (newFlexible : ∃ t,t≠1 ∧ Accepts v 1 Y t) :
    LeftSoleBudget v b X Y := by
  have cpos := flexible_second_holder_implies_rigid v c diff move newFlexible
  obtain ⟨atOther,_,_⟩ := rotating_rigid_holder_quote v c 0 1 2
    (by decide) (by decide) (by decide) move oldRigid
  have eld : X≠Y := by
    intro eq
    apply diff (Equiv.refl _)
    funext a
    exact congrFun eq a
  have noR : ¬Accepts v 1 Y 0 := fun h =>
    different_partition_reciprocal c.pos (c.flip.exhaustive eld.symm) diff.flip 0 1 (by decide) atOther.1 h
  obtain ⟨j,jn,act⟩ := newFlexible
  have j2 : j=2 := only_third 1 0 2 j (by decide) (by decide) (by decide) jn (fun e => noR (e ▸ act))
  have bS : Accepts v 1 Y 2 := j2 ▸ act
  have neY := receipt_injective v c.pos Y c.fullY c.fairY
  have distinct : Y 0≠X 0 := fun h => (by decide : (0:Agent)≠1) (neY (h.trans move.symm))
  have noHigh := one_alt_with_rigid_divider_blocks_strict_bank v c.flip 0 2 1
    (by decide) (by decide) (by decide) distinct bS cpos
  have ae : val (v 0) (Y 0)=b 0 := le_antisymm noHigh atOther.2.1
  have altpaid : b 0≤val (v 0) (X 0) := by simpa only [move] using atOther.2.2
  have astrict : b 0<val (v 0) (X 0) := by
    apply lt_of_le_of_ne altpaid
    intro h
    exact distinct (c.gen 0 (ae.trans h))
  have Cfloor : FloorAlternate v 2 X (b 2) :=
    (c.matched 2).resolve_right (by
      rintro ⟨a,an,pay,_,_⟩
      exact cpos a an pay)
  obtain ⟨H,mh⟩ := max_physical_head_exists (v 2) (Y 2)
    (nonempty_receipts v c.pos Y c.fullY c.fairY 2)
  obtain ⟨g,gg,hg⟩ := mh.1
  obtain ⟨t,th⟩ := cross.2.2.1
  have wt := mem_inter.mp th
  have out : (Y 2).erase g≠X 2 := by
    intro e
    have q : t∈Y 2 := mem_of_mem_erase (e.symm ▸ wt.1)
    exact disjoint_left.mp (full_disjoint Y c.fullY (by decide : (0:Agent)≠2)) wt.2 q
  have ub := fresh_own_head_below_row_potential v c.pos 2 Y X c.fullY c.fairY
    (c.max 2) g gg out (fun Z zf ze => (c.exclusive Z zf ze).symm)
  rw [hg] at ub
  have sl := rigid_max_head_above_others v c.pos Y 2 cpos mh
  have fsmall : val (v 2) (X 0)<b 2 := by
    rw [←move]
    exact (sl 1 (by decide)).trans_le ub
  have rsmall : val (v 2) (Y 0)<b 2 := (sl 0 (by decide)).trans_le ub
  obtain ⟨t,tn,ac,qp,pp⟩ := Cfloor
  have t1 : t=1 := only_third 2 0 1 t (by decide) (by decide) (by decide) tn (by
    intro eq
    exact (not_lt_of_ge (eq ▸ pp)) fsmall)
  have payP : b 2≤val (v 2) (X 1) := t1 ▸ pp
  have cToP : Accepts v 2 X 1 := t1 ▸ ac
  have tx := named_full_total (v 2) X c.fullX 0 1 2 (by decide) (by decide) (by decide)
  have ty := named_full_total (v 2) Y c.fullY 0 1 2 (by decide) (by decide) (by decide)
  rw [move] at ty
  have cs : b 2<val (v 2) (Y 2) := by linarith
  have neBQ : ¬Accepts v 1 X 2 := fun h => different_partition_reciprocal c.pos (c.exhaustive eld)
    diff 1 2 (by decide) h cToP
  have bLess : b 1≤val (v 1) (X 0) := by
    rcases c.matched 1 with ⟨a,an,pay,_,alt⟩ | ⟨a,an,_,own,_⟩
    · have a0 : a=0 := only_third 1 2 0 a (by decide) (by decide) (by decide) an
        (fun e => neBQ (e ▸ pay))
      exact a0 ▸ alt
    · simpa only [move] using own
  exact ⟨atOther.1,bS,cpos,ae,astrict,cs,fsmall,rsmall,payP,qp,cToP,neBQ,bLess⟩

theorem rotation_left_sole_refuses_common_if_strict (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (cross : ExteriorCross X Y)
    (oldRigid : RigidOn v 0 X) (hi : b 2<val (v 2) (X 2)) : ¬Accepts v 1 X 0 := by
  intro alt
  obtain ⟨t,ht⟩ := cross.2.2.1
  have mem := mem_inter.mp ht
  have diff : X 2≠Y 2 := fun eq =>
    disjoint_left.mp (full_disjoint Y c.fullY (by decide : (0:Agent)≠2)) mem.2 (eq ▸ mem.1)
  exact (not_lt_of_ge (one_alt_with_rigid_divider_blocks_strict_bank v c 2 0 1
    (by decide) (by decide) (by decide) diff alt oldRigid)) hi

theorem rotation_left_sole_own_heads_below_third (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (move : Y 1=X 0) (cross : ExteriorCross X Y)
    (status : LeftSoleBudget v b X Y) (two : 2≤(X 0).card)
    {H : ℝ} (head : MaxPhysicalHead (v 1) (Y 2) H) :
    (∀ g∈X 0,val (v 1) ((X 0).erase g)<H) ∧ val (v 1) (Y 0)<H := by
  obtain ⟨t,ht⟩ := cross.2.2.1
  have tt := mem_inter.mp ht
  have diff : Y 2≠X 2 := by
    intro eq
    exact disjoint_left.mp (full_disjoint Y c.fullY (by decide : (0:Agent)≠2)) tt.2 (eq.symm ▸ tt.1)
  have difference : Y≠X := fun e => diff (congrFun e 2)
  have noR : ¬Accepts v 1 Y 0 := fun h =>
    different_partition_reciprocal c.pos (c.flip.exhaustive difference)
      (by
        intro r he
        have h1 := congrFun he 2

        have unique := (crossing_moving_others_unique v c move cross).2
        apply unique (r 2)
        exact h1)
      0 1 (by decide) status.left_at_other h
  have costs (g : G) (hg : g∈Y 1) : val (v 1) ((Y 1).erase g)<H := by
    have remaining : ((Y 1).erase g).Nonempty := by
      apply card_pos.mp
      rw [card_erase_of_mem hg,move]
      omega
    exact strict_unique_bank_forbids_dear_divider_head v c.flip 2 1 0
      (by decide) (by decide) (by decide) diff status.third_strict status.left_at_other noR
      g hg remaining head
  refine ⟨by simpa only [move] using costs,?_⟩
  by_contra! hp
  apply noR
  intro a g hg
  fin_cases a
  · exact val_erase_le (v 1) (fun u=>(c.pos 1 u).le) g _ hg
  · exact (costs g hg).le.trans hp
  · exact (head.2 g hg).trans hp

theorem rotation_left_sole_pair_impossible (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (move : Y 1=X 0) (cross : ExteriorCross X Y)
    (status : LeftSoleBudget v b X Y)
    (nonF : 2≤(X 0).card) (nonB : 2≤(X 1).card) (nonC : 2≤(X 2).card)
    (pair : (Y 2).card=2) : False := by
  have yn := nonempty_receipts v c.pos Y c.fullY c.fairY 2
  obtain ⟨H1,m1⟩ := max_physical_head_exists (v 1) (Y 2) yn
  obtain ⟨H2,m2⟩ := max_physical_head_exists (v 2) (Y 2) yn
  have head1 := (rotation_left_sole_own_heads_below_third v c move cross status nonF m1).1
  have head2 : ∀ g∈X 0,val (v 2) ((X 0).erase g)<H2 := by
    intro g hg
    have high := rigid_max_head_above_others v c.pos Y 2 status.rigid_third m2 1 (by decide)
    rw [move] at high
    exact (val_erase_le (v 2) (fun u=>(c.pos 2 u).le) g _ hg).trans_lt high
  have marker (i : Agent) {h : ℝ} (mh : MaxPhysicalHead (v i) (Y 2) h) :
      ∃ g : G, g∉X 0 ∧ v i g=h := by
    obtain ⟨t,tt,hg⟩ := mh.1
    have one : ((Y 2).erase t).card=1 := by rw [card_erase_of_mem tt,pair]
    obtain ⟨g,g0⟩ := card_eq_one.mp one
    have gg : g∈Y 2 := mem_of_mem_erase (g0.symm ▸ mem_singleton_self g)
    have h' : v i g=h := by simpa [g0,val] using hg
    refine ⟨g,fun x => disjoint_left.mp (full_disjoint Y c.fullY (by decide : (1:Agent)≠2)) (move.symm ▸ x) gg,h'⟩
  obtain ⟨g,gout,gp⟩ := marker 1 m1
  obtain ⟨h,hout,hp⟩ := marker 2 m2
  have banks : X 0≠Y 0 := by
    intro h
    exact (by decide : (1:Agent)≠0) (receipt_injective v c.pos Y c.fullY c.fairY (move.trans h))
  exact strict_unique_bank_with_outside_head_paying_atoms v c 0 1 2
    (by decide) (by decide) (by decide) banks status.left_strict_common nonB nonC g h gout hout
    (fun t tt => (head1 t tt).le.trans (ge_of_eq gp))
    (fun t tt => (head2 t tt).le.trans (ge_of_eq hp))

end AllocationTheory.AllInventory

namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

structure LeftSoleRawDeficit (v : Price) (b : Agent → ℝ) (X Y : Bills) : Prop where
  betaC_exact_X : val (v 2) (X 2)=b 2
  B_accepts_F_on_X : Accepts v 1 X 0
  headsB : ∀ H, MaxPhysicalHead (v 1) (X 0) H →
      val (v 1) (X 2)<H ∧ ∀ g∈X 1,val (v 1) ((X 1).erase g)<H

theorem rotation_left_sole_raw_deficit (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (move : Y 1=X 0) (cross : ExteriorCross X Y)
    (status : LeftSoleBudget v b X Y) (wB : 2≤(X 1).card) :
    LeftSoleRawDeficit v b X Y := by
  have moveA : X 0≠Y 0 := by
    intro e
    exact (by decide : (1:Agent)≠0)
      (receipt_injective v c.pos Y c.fullY c.fairY (move.trans e))
  have no : ¬ DividingFee v X 0 1 2 := by
    intro paid
    exact strict_unique_bank_with_outside_subpacket_fees v c 0 1 2
      (by decide) (by decide) (by decide) moveA status.left_strict_common
      paid (Or.inl (status.third_alternate 0))
  have allH (H : ℝ) (head : MaxPhysicalHead (v 1) (X 0) H) :
      val (v 1) (X 2)<H ∧ ∀ g∈X 1,val (v 1) ((X 1).erase g)<H := by
    constructor
    · by_contra! hi
      exact no (Or.inl (fun g hg=>(head.2 g hg).trans hi))
    · intro g gg
      by_contra! hi
      have sub := erase_subset g (X 1)
      have non : ((X 1).erase g).Nonempty := by
        apply card_pos.mp
        rw [card_erase_of_mem gg]
        omega
      have proper : (X 1).erase g≠X 1 := fun e => notMem_erase _ _ (e.symm ▸ gg)
      exact no (Or.inr ⟨_,sub,non,proper,fun t tt=>(head.2 t tt).trans hi⟩)
  obtain ⟨H,ma⟩ := max_physical_head_exists (v 1) (X 0)
    (nonempty_receipts v c.pos X c.fullX c.fairX 0)
  have old := allH H ma
  have fundF := max_physical_head_le_whole (v 1) (fun u=>(c.pos 1 u).le) ma
  have bF : Accepts v 1 X 0 := by
    intro i g hg
    fin_cases i
    · exact val_erase_le (v 1) (fun u=>(c.pos 1 u).le) g _ hg
    · exact (old.2 g hg).le.trans fundF
    · exact (val_erase_le (v 1) (fun u=>(c.pos 1 u).le) g _ hg).trans (old.1.le.trans fundF)
  have cEq : val (v 2) (X 2)=b 2 := by
    apply le_antisymm _ status.third_pays_old_own
    by_contra! gt
    exact rotation_left_sole_refuses_common_if_strict v c cross
      (by
        intro j j0 ac

        have diff : DifferentPartitions X Y := by
          intro r e
          have h := congrFun e (r.symm 1)
          have uniqueness := (crossing_moving_others_unique v c move cross).1
          have q : X 1 = Y (r.symm 1) := by simpa only [reorder,r.apply_symm_apply] using h
          exact uniqueness _ q.symm
        have different : X≠Y := by
          intro e; apply diff (Equiv.refl _); funext t; exact congrFun e t
        apply different_partition_three_flexible c.pos (c.exhaustive different) diff
        intro r
        fin_cases r
        · exact ⟨j,j0,ac⟩
        · exact ⟨0,by decide,bF⟩
        · exact ⟨1,by decide,status.third_alternate⟩)
      gt bF
  exact ⟨cEq,bF,allH⟩

theorem rotation_left_sole_right_quote_strictly_grows (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (diff : DifferentPartitions X Y)
    (move : Y 1=X 0) (cross : ExteriorCross X Y)
    (status : LeftSoleBudget v b X Y) (small : (X 0).card≤3)
    (wX : ∀ a,2≤(X a).card) (wY : ∀ a,2≤(Y a).card) :
    val (v 1) (X 1)<b 1 ∧ b 1≤val (v 1) (Y 2) := by
  have deficit := rotation_left_sole_raw_deficit v c move cross status (wX 1)
  have no := (not_double_mark_on_small_rotating_board v c move cross small wX wY).1
  have cx : FloorAlternate v 2 X (b 2) := ⟨1,by decide,status.third_alternate,
    status.third_pays_old_own,status.third_pays_old_outside⟩
  have notBx : ¬ FloorAlternate v 1 X (b 1) := fun h=>no ⟨h,cx⟩
  have first : val (v 1) (X 1)<b 1 := by
    by_contra! low
    exact notBx ⟨0,by decide,deficit.B_accepts_F_on_X,low,status.right_quote_cap⟩
  have old : X≠Y := by
    intro h
    apply diff (Equiv.refl _)
    funext a
    exact congrFun h a
  obtain ⟨p,pn,ac,_,fee⟩ := (c.matched 1).resolve_left notBx
  have notA : ¬Accepts v 1 Y 0 := fun alt =>
    different_partition_reciprocal c.pos (c.flip.exhaustive old.symm)
      diff.flip 0 1 (by decide) status.left_at_other alt
  have p2 : p=2 := only_third 1 0 2 p (by decide) (by decide) (by decide) pn
    (fun e=>notA (e ▸ ac))
  exact ⟨first,p2 ▸ fee⟩

theorem rotating_small_third_pairs_impossible (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (diff : DifferentPartitions X Y)
    (move : Y 1=X 0) (cross : ExteriorCross X Y)
    (small : (X 0).card≤3) (nonX : ∀ a,2≤(X a).card) (nonY : ∀ a,2≤(Y a).card)
    (oldPair : (X 2).card=2) (newPair : (Y 2).card=2) : False := by
  rcases rotating_either_single_rigid v c diff move cross small nonX nonY with l | r
  · exact rotation_left_sole_pair_impossible v c move cross
      (rotation_left_sole_budget v c diff move cross l.1 l.2.1) (nonX 0) (nonX 1) (nonX 2) newPair
  · let p : Equiv.Perm Agent := Equiv.swap 0 1
    let w := rowPrice p v
    let cc := c.flip.labelling p
    have d := diff.flip.labelling p
    have mv : reorder X p 1=reorder Y p 0 := move.symm
    have cr : ExteriorCross (reorder Y p) (reorder X p) := by
      change (Y 0∩X 1).Nonempty ∧ (Y 0∩X 2).Nonempty ∧ (Y 2∩X 1).Nonempty ∧ (Y 2∩X 2).Nonempty
      exact ⟨by simpa only [inter_comm] using cross.1,by simpa only [inter_comm] using cross.2.2.1,
        by simpa only [inter_comm] using cross.2.1,by simpa only [inter_comm] using cross.2.2.2⟩
    have home : RigidOn w 0 (reorder Y p) := (rigid_rotate_iff v p Y 0).mpr r.1
    obtain ⟨j,jn,yes⟩ := r.2.1
    have away : ∃ t,t≠1 ∧ Accepts w 1 (reorder X p) t := by
      refine ⟨p.symm j,?_ ,?_⟩
      · intro h
        have pe := congrArg p h
        exact jn (by simpa only [p.apply_symm_apply,show p 1=0 by decide] using pe)
      · change Accepts v 0 (reorder X p) (p.symm j)
        exact (accepts_reorder v 0 X p _).mpr (by simpa only [p.apply_symm_apply] using yes)
    exact rotation_left_sole_pair_impossible w cc mv cr
      (rotation_left_sole_budget w cc d mv cr home away) (nonY 1) (nonY 0) (nonY 2) oldPair

end AllocationTheory.AllInventory
