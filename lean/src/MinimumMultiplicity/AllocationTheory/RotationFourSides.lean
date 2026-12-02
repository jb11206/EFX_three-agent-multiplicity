import MinimumMultiplicity.AllocationTheory.RotationSoleBudget

namespace AllocationTheory.AllInventory
open Finset
variable {k:Nat}
local notation "G" => Fin (k+3)
local notation "Bills" => Agent→Finset G
local notation "Market" => Agent→G→ℝ
theorem rotating_at_least_one_rigid (v:Market){b:Agent→ℝ}{X Y:Bills}
    (c:QuotePair v b X Y)(d:DifferentPartitions X Y)(mv:Y 1=X 0):
    RigidOn v 0 X ∨ RigidOn v 1 Y:=by
  by_contra! h
  have flex (i:Agent)(T:Bills)(r:¬RigidOn v i T):∃j,j≠i∧Accepts v i T j:=by
    unfold RigidOn at r; push Not at r;exact r
  exact not_both_rigid_in_quote_pair v c 2
    (flexible_rotating_holder_implies_rigid v c d mv (flex 0 X h.1))
    (flexible_second_holder_implies_rigid v c d mv (flex 1 Y h.2))

theorem rotating_pair_blocks_right_sole (v:Market){b:Agent→ℝ}{X Y:Bills}
    (c:QuotePair v b X Y)(diff:DifferentPartitions X Y)(move:Y 1=X 0)(cross:ExteriorCross X Y)
    (nonY:∀i,2≤(Y i).card) (oldPair:(X 2).card=2)
    (right:RigidOn v 1 Y)(flex:∃j,j≠0 ∧ Accepts v 0 X j):False:=by
  let p : Equiv.Perm Agent := Equiv.swap 0 1
  let w := rowPrice p v
  let cc := c.flip.labelling p
  have d := diff.flip.labelling p
  have mv : reorder X p 1=reorder Y p 0 := move.symm
  have cr : ExteriorCross (reorder Y p) (reorder X p) := by
    change (Y 0∩X 1).Nonempty ∧ (Y 0∩X 2).Nonempty ∧ (Y 2∩X 1).Nonempty ∧ (Y 2∩X 2).Nonempty
    exact ⟨by simpa only [inter_comm] using cross.1,by simpa only [inter_comm] using cross.2.2.1,
      by simpa only [inter_comm] using cross.2.1,by simpa only [inter_comm] using cross.2.2.2⟩
  have home : RigidOn w 0 (reorder Y p) := (rigid_rotate_iff v p Y 0).mpr right
  obtain ⟨j,jn,yes⟩ := flex
  have away : ∃ t,t≠1 ∧ Accepts w 1 (reorder X p) t := by
    refine ⟨p.symm j,?_ ,?_⟩
    · intro h
      have pe := congrArg p h
      exact jn (by simpa only [p.apply_symm_apply,show p 1=0 by decide] using pe)
    · change Accepts v 0 (reorder X p) (p.symm j)
      exact (accepts_reorder v 0 X p _).mpr (by simpa only [p.apply_symm_apply] using yes)
  exact rotation_left_sole_pair_impossible w cc mv cr
    (rotation_left_sole_budget w cc d mv cr home away) (nonY 1) (nonY 0) (nonY 2) oldPair

theorem rotating_two_pairs_force_both_rigid (v:Market){b:Agent→ℝ}{X Y:Bills}
    (c:QuotePair v b X Y)(d:DifferentPartitions X Y)(mv:Y 1=X 0)(cr:ExteriorCross X Y)
    (nonX:∀i,2≤(X i).card)(nonY:∀i,2≤(Y i).card)
    (oldPair:(X 2).card=2)(newPair:(Y 2).card=2):
    RigidOn v 0 X ∧ RigidOn v 1 Y:=by
  rcases rotating_at_least_one_rigid v c d mv with h|h
  · exact ⟨h,fun j ne yes=>rotation_left_sole_pair_impossible v c mv cr
      (rotation_left_sole_budget v c d mv cr h ⟨j,ne,yes⟩) (nonX 0) (nonX 1) (nonX 2) newPair⟩
  · exact ⟨fun j ne yes=>rotating_pair_blocks_right_sole v c d mv cr nonY oldPair h ⟨j,ne,yes⟩,h⟩
end AllocationTheory.AllInventory
