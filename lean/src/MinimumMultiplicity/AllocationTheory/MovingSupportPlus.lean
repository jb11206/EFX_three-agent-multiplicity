import MinimumMultiplicity.AllocationTheory.NoCommonTriple

namespace AllocationTheory.AllInventory

open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

theorem no_above_floor_proper_part_of_other_board (v : Price) (hp : Positive v)
    {b : ℝ} (mx : MaximalPotential v b) {X Y : Bills} (pair : ExhaustivePair v X Y)
    (T : Finset G) (diff : T ≠ X 0) (j : Agent) (cut : T ⊂ Y j) :
    val (v 0) T ≤ b := by
  by_contra! hi
  by_cases z : j=0
  · subst j
    exact diff (old_physical_peeling v hp mx pair.swap T cut hi)
  · obtain ⟨g,gg,del⟩ := ssubset_iff_exists_subset_erase.mp cut
    have pay := old_foreign_head_le_maximum v hp mx Y pair.fullY pair.fairY j z g gg
    exact (not_lt_of_ge ((val_mono _ (fun g => (hp 0 g).le) del).trans pay)) hi

theorem no_mutual_swap_at_unique_paid_bank (v : Price) (hp : Positive v)
    {b : ℝ} (mx : MaximalPotential v b)
    (K P Q : Finset G) (Y : Bills)
    (old : ExhaustivePair v (![K,P,Q] : Bills) Y) (miss : ∀ i, Y i ≠ K)
    (floor : b ≤ val (v 0) K) (p q : G) (pP : p∈P) (qQ : q∈Q)
    (pn : (P.erase p).Nonempty) (qn : (Q.erase q).Nonempty)
    (a : v 1 p ≤ v 1 q) (b' : v 2 q ≤ v 2 p) :
    False := by
  have pq := full_disjoint ![K,P,Q] old.fullX (i:=1) (j:=2) (by decide)
  have noP : q ∉ P := fun t => disjoint_left.mp pq t qQ
  have noQ : p ∉ Q := fun t => disjoint_left.mp pq pP t
  let U := insert q (P.erase p)
  let V := insert p (Q.erase q)
  have up : val (v 1) P ≤ val (v 1) U := by
    change val (v 1) P ≤ val (v 1) (insert q (P.erase p))
    rw [erase_substitute_total _ _ _ _ pP noP]
    linarith
  have vp : val (v 2) Q ≤ val (v 2) V := by
    change val (v 2) Q ≤ val (v 2) (insert p (Q.erase q))
    rw [erase_substitute_total _ _ _ _ qQ noQ]
    linarith
  have f1 : Accepts v 1 ![K,U,V] 1 := by
    intro i g hg;fin_cases i
    · exact (old.fairX 1 0 g hg).trans up
    · exact val_erase_le _ (fun x => (hp 1 x).le) _ _ hg
    · exact (cheaper_replace_preserves_heads (v 1) Q P q p qQ noQ a
        (old.fairX 1 2) g hg).trans up
  have f2 : Accepts v 2 ![K,U,V] 2 := by
    intro i g hg;fin_cases i
    · exact (old.fairX 2 0 g hg).trans vp
    · exact (cheaper_replace_preserves_heads (v 2) P Q p q pP noP b'
        (old.fairX 2 1) g hg).trans vp
    · exact val_erase_le _ (fun x => (hp 2 x).le) _ _ hg
  exact one_bank_crossing_paid_impossible v hp mx K P Q U V Y old miss floor
    (physical_single_swap_cross P Q pq p q pP qQ pn qn) f1 f2

theorem sender_old_heads_under_leaf (v : Price) (hp : Positive v)
    {b : ℝ} (mx : MaximalPotential v b)
    (F P Q : Finset G) (Y : Bills) (pair : ExhaustivePair v (![F,P,Q] : Bills) Y)
    (miss : Y 0 ≠ F) (hiF : b < val (v 0) F)
    {h : ℝ} (fm : MaxPhysicalHead (v 1) F h)
    (low : val (v 1) (P ∪ Q) < 2 * h) :
    (∀ p∈P, val (v 1) (P.erase p) < h) ∧ (∀ q∈Q, val (v 1) (Q.erase q) < h) := by
  have d := full_disjoint ![F,P,Q] pair.fullX (i:=1) (j:=2) (by decide)
  have pool := bank_pool_old_complement F P Q pair.fullX
  have nB := fun g => (hp 1 g).le
  have nC := fun g => (hp 2 g).le
  obtain ⟨a,aa,ah⟩ := fm.1
  have oldP : h ≤ val (v 1) P := ah ▸ pair.fairX 1 0 a aa
  have sum : val (v 1) (P ∪ Q) = val (v 1) P + val (v 1) Q := sum_union d
  constructor
  · intro p pP
    by_contra! keep
    let U := P.erase p
    let V := insert p Q
    have noQ : p ∉ Q := fun hh => disjoint_left.mp d pP hh
    have dv : Disjoint U V := by
      refine disjoint_left.mpr ?_
      intro g gu gv
      rcases mem_insert.mp gv with rfl | gq
      · exact (mem_erase.mp gu).1 rfl
      · exact disjoint_left.mp d (mem_erase.mp gu).2 gq
    have j : U ∪ V = P ∪ Q := by
      ext g
      by_cases eq : g=p
      · subst g; simp [U,V,pP]
      · simp [U,V,eq]
    have full : Full (![F,U,V] : Bills) := full_from_bank_pool dv (j.trans pool)
    have vc : val (v 1) V < h := by
      change val (v 1) (insert p Q) < h
      rw [val_insert _ _ _ noQ]
      have pp := val_erase (v 1) p P pP
      linarith
    have paidU : Accepts v 1 ![F,U,V] 1 := by
      intro i g hg;fin_cases i
      · exact (fm.2 g hg).trans keep
      · exact val_erase_le _ nB _ _ hg
      · exact (val_erase_le _ nB _ _ hg).trans (vc.le.trans keep)
    have vinc : val (v 2) Q ≤ val (v 2) V := val_mono _ nC (subset_insert _ _)
    have paidV : Accepts v 2 ![F,U,V] 2 := by
      intro i g hg;fin_cases i
      · exact (pair.fairX 2 0 g hg).trans vinc
      · exact (head_mono (v 2) nC (erase_subset p P) g).trans
          ((pair.fairX 2 1 g (mem_erase.mp hg).2).trans vinc)
      · exact val_erase_le _ nC _ _ hg
    have diff : V ≠ Q := fun e => noQ (e ▸ mem_insert_self _ _)
    exact strict_unique_bank_paid_cut_impossible v hp mx F P Q U V Y pair miss hiF full diff
      paidU paidV
  · intro q qQ
    have cheap : val (v 1) Q < h := by linarith
    exact (val_erase_le _ nB _ _ qQ).trans_lt cheap

end AllocationTheory.AllInventory
