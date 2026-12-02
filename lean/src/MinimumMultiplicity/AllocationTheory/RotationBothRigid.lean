import MinimumMultiplicity.AllocationTheory.RotationNoCross
import MinimumMultiplicity.AllocationTheory.RotationRigidBudget

namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

def ExteriorCross (X Y : Bills) : Prop :=
  (X 1∩Y 0).Nonempty ∧ (X 1∩Y 2).Nonempty ∧
  (X 2∩Y 0).Nonempty ∧ (X 2∩Y 2).Nonempty

theorem crossing_moving_others_unique (v : Price) {b : Agent → ℝ}
    {X Y : Bills} (c : QuotePair v b X Y) (move : Y 1=X 0) (cross : ExteriorCross X Y) :
    (∀ a, Y a≠X 1) ∧ (∀ a, Y a≠X 2) := by
  have neX := receipt_injective v c.pos X c.fullX c.fairX
  have sep := full_disjoint X c.fullX (by decide : (1:Agent)≠2)
  have imp (S : Finset G) (s0 : (X 1∩S).Nonempty) (s1 : (X 2∩S).Nonempty) :
      S≠X 1 ∧ S≠X 2 := by
    obtain ⟨p,hp⟩ := s0
    obtain ⟨q,hq⟩ := s1
    obtain ⟨p1,ps⟩ := mem_inter.mp hp
    obtain ⟨q2,qs⟩ := mem_inter.mp hq
    exact ⟨fun h=>disjoint_left.mp sep (h ▸ qs) q2, fun h=>disjoint_left.mp sep p1 (h ▸ ps)⟩
  have U := imp (Y 0) cross.1 cross.2.2.1
  have V := imp (Y 2) cross.2.1 cross.2.2.2
  constructor <;> intro a <;> fin_cases a
  · exact U.1
  · exact fun h => (by decide : (0:Agent)≠1) (neX (move.symm.trans h))
  · exact V.1
  · exact U.2
  · exact fun h => (by decide : (0:Agent)≠2) (neX (move.symm.trans h))
  · exact V.2

private theorem flip_swap_cross {X Y : Bills} (cross : ExteriorCross X Y) :
    ExteriorCross (reorder Y (Equiv.swap 0 1)) (reorder X (Equiv.swap 0 1)) := by
  change (Y 0∩X 1).Nonempty ∧ (Y 0∩X 2).Nonempty ∧
    (Y 2∩X 1).Nonempty ∧ (Y 2∩X 2).Nonempty
  exact ⟨by simpa only [inter_comm] using cross.1,by simpa only [inter_comm] using cross.2.2.1,
    by simpa only [inter_comm] using cross.2.1,by simpa only [inter_comm] using cross.2.2.2⟩

private theorem no_attainment_on_rigid (v : Price) (b : Agent → ℝ) (Z : Bills)
    (i : Agent) (h : RigidOn v i Z) : ¬ FloorAlternate v i Z (b i) := by
  rintro ⟨j,jn,ac,_,_⟩
  exact h j jn ac

theorem not_double_mark_on_small_rotating_board (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (move : Y 1=X 0) (cross : ExteriorCross X Y)
    (small : (X 0).card≤3) (nonX : ∀ a,2≤(X a).card) (nonY : ∀ a,2≤(Y a).card) :
    (¬ (FloorAlternate v 1 X (b 1) ∧ FloorAlternate v 2 X (b 2))) ∧
    (¬ (FloorAlternate v 0 Y (b 0) ∧ FloorAlternate v 2 Y (b 2))) := by
  obtain ⟨mP,mQ⟩ := crossing_moving_others_unique v c move cross
  refine ⟨fun h => not_same_board_at_small_rigid_receipt v c small mP mQ (nonX 1) (nonX 2) h.1 h.2,?_⟩
  let r : Equiv.Perm Agent := Equiv.swap 0 1
  let w := rowPrice r v
  let p := c.flip.labelling r
  have mv : reorder X r 1=reorder Y r 0 := move.symm
  have sz : (reorder Y r 0).card≤3 := by
    change (Y 1).card≤3
    rw [move];exact small
  have cr : ExteriorCross (reorder Y r) (reorder X r) := flip_swap_cross cross
  obtain ⟨m1,m2⟩ := crossing_moving_others_unique w p mv cr
  intro h
  have first := row_alternate_relabel v r 1 Y (b 0) h.1
  have second := row_alternate_relabel v r 2 Y (b 2) h.2
  exact not_same_board_at_small_rigid_receipt w p sz m1 m2 (nonY 0) (nonY 2) first second

theorem rotating_two_rigid_holders_impossible (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (move : Y 1=X 0) (cross : ExteriorCross X Y)
    (small : (X 0).card≤3) (nonX : ∀ a,2≤(X a).card) (nonY : ∀ a,2≤(Y a).card)
    (left : RigidOn v 0 X) (right : RigidOn v 1 Y) : False := by
  have hg := not_double_mark_on_small_rotating_board v c move cross small nonX nonY
  have noX := no_attainment_on_rigid v b X 0 left
  have noY := no_attainment_on_rigid v b Y 1 right
  rcases c.matched 2 with CX | CY
  · exact hg.1 ⟨(c.matched 1).resolve_right noY,CX⟩
  · exact hg.2 ⟨(c.matched 0).resolve_left noX,CY⟩

theorem rotating_either_single_rigid (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (diff : DifferentPartitions X Y)
    (move : Y 1=X 0) (cross : ExteriorCross X Y)
    (small : (X 0).card≤3) (nonX : ∀ a,2≤(X a).card) (nonY : ∀ a,2≤(Y a).card) :
    (RigidOn v 0 X ∧ (∃ j, j≠1 ∧ Accepts v 1 Y j) ∧
      FloorAlternate v 1 Y (b 1) ∧ FloorAlternate v 2 X (b 2)) ∨
    (RigidOn v 1 Y ∧ (∃ j, j≠0 ∧ Accepts v 0 X j) ∧
      FloorAlternate v 0 X (b 0) ∧ FloorAlternate v 2 Y (b 2)) := by
  classical
  have hg := not_double_mark_on_small_rotating_board v c move cross small nonX nonY
  have flipRigid {i : Agent} {Z : Bills}
      (no : ¬RigidOn v i Z) : ∃ j, j≠i ∧ Accepts v i Z j := by
    unfold RigidOn at no
    push Not at no
    exact no
  by_cases left : RigidOn v 0 X
  · have rightNot : ¬RigidOn v 1 Y := rotating_two_rigid_holders_impossible v c move cross small nonX nonY left
    have right := flipRigid rightNot
    have rigidC := flexible_second_holder_implies_rigid v c diff move right
    have qC := (c.matched 2).resolve_right (no_attainment_on_rigid v b Y 2 rigidC)
    exact Or.inl ⟨left,right,(c.matched 1).resolve_left (fun h => hg.1 ⟨h,qC⟩),qC⟩
  · have flexL := flipRigid left
    have rigidC := flexible_rotating_holder_implies_rigid v c diff move flexL
    have qC := (c.matched 2).resolve_left (no_attainment_on_rigid v b X 2 rigidC)
    have rigR : RigidOn v 1 Y := by
      by_contra not
      exact not_both_rigid_in_quote_pair v c 2 rigidC
        (flexible_second_holder_implies_rigid v c diff move (flipRigid not))
    exact Or.inr ⟨rigR,flexL,(c.matched 0).resolve_right (fun h => hg.2 ⟨h,qC⟩),qC⟩

end AllocationTheory.AllInventory
