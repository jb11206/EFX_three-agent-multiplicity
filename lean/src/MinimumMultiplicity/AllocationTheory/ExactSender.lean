import MinimumMultiplicity.AllocationTheory.RigidPath

namespace AllocationTheory.AllInventory

open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

theorem strict_unique_bank_paid_cut_impossible (v : Price) (hp : Positive v)
    {b : ℝ} (mx : MaximalPotential v b)
    (K P Q U V : Finset G) (Y : Bills)
    (old : ExhaustivePair v (![K,P,Q] : Bills) Y) (miss : Y 0 ≠ K)
    (high : b < val (v 0) K) (new : Full (![K,U,V] : Bills)) (diff : V ≠ Q)
    (au : Accepts v 1 ![K,U,V] 1) (av : Accepts v 2 ![K,U,V] 2) :
    False := by
  have fair := strict_crossing_bank_lifts v hp mx K U V new high au av
  rcases old.exhaust _ new fair with x | y
  · exact diff (congrFun x 2)
  · exact miss (congrFun y 0).symm

theorem strict_rigid_bank_no_raw_split (v : Price) (hp : Positive v)
    {b : ℝ} (mx : MaximalPotential v b)
    (K P Q : Finset G) (Y : Bills)
    (old : ExhaustivePair v (![K,P,Q] : Bills) Y) (miss : Y 0 ≠ K)
    (high : b < val (v 0) K) (rigid : RigidOn v 2 ![K,P,Q])
    (D : Finset G) (ds : D ⊆ bankPool K)
    (dn : D.Nonempty) (dr : (bankPool K \ D).Nonempty)
    {hC hB : ℝ} (cHead : ∀ g ∈ K, val (v 2) (K.erase g) ≤ hC)
    (bHead : ∀ g ∈ K, val (v 1) (K.erase g) ≤ hB)
    (pD : hC ≤ val (v 2) D) (pE : hC ≤ val (v 2) (bankPool K \ D))
    (chooser : ∀ U ⊆ bankPool K,
      hB ≤ max (val (v 1) U) (val (v 1) (bankPool K \ U))) :
    False := by
  let S := bankPool K
  have nC : ∀ g, 0 ≤ v 2 g := fun g => (hp 2 g).le
  have nB : ∀ g, 0 ≤ v 1 g := fun g => (hp 1 g).le
  have pp := bank_pool_old_complement K P Q old.fullX
  have nq := nonempty_receipts v hp _ old.fullX old.fairX 2
  obtain ⟨H,ma⟩ := max_physical_head_exists (v 2) Q nq
  obtain ⟨g,gq,ge⟩ := ma.1
  have ch : val (v 2) P < val (v 2) (Q.erase g) := ge ▸
    rigid_max_head_above_others v hp ![K,P,Q] 2 rigid ma 1 (by decide)
  obtain ⟨U,us,_,_,cu,cv,uv,vu⟩ := TwoRow.balance (v 2) nC S D ds dn dr
  let V := S \ U
  have cU : hC ≤ val (v 2) U := (le_min pD pE).trans cu
  have cV : hC ≤ val (v 2) V := (le_min pD pE).trans cv
  have dc : Disjoint U V := disjoint_left.mpr fun x xu xv => (mem_sdiff.mp xv).2 xu
  have join : U ∪ V = S := union_sdiff_of_subset us
  have ⟨nU,nV⟩ := scalar_cut_excludes_rigid_whole (v 2) nC P Q U V g gq ch
    (join.trans pp.symm) dc uv vu
  have finish (T W : Finset G) (tw : Disjoint T W) (ts : T ∪ W = S)
      (aW : ¬Q ⊆ W) (cb : hB ≤ val (v 1) T)
      (cc : hC ≤ val (v 2) W) (pref : val (v 1) W ≤ val (v 1) T)
      (guard : TwoRow.Pays (v 2) W T) : False := by
    have payT : Accepts v 1 ![K,T,W] 1 := by
      intro i g hg;fin_cases i
      · exact (bHead g hg).trans cb
      · exact val_erase_le (v 1) nB g T hg
      · exact (val_erase_le (v 1) nB g W hg).trans pref
    have payW : Accepts v 2 ![K,T,W] 2 := by
      intro i g hg;fin_cases i
      · exact (cHead g hg).trans cc
      · exact guard g hg
      · exact val_erase_le (v 2) nC g W hg
    exact strict_unique_bank_paid_cut_impossible v hp mx K P Q T W Y old miss high
      (full_from_bank_pool tw ts) (fun e => aW (e ▸ Subset.rfl)) payT payW
  have cash := chooser U us
  rcases le_total (val (v 1) U) (val (v 1) V) with l | r
  · exact finish V U dc.symm ((union_comm V U).trans join) nU
      ((max_eq_right l) ▸ cash) cU l uv
  · exact finish U V dc join nV ((max_eq_left r) ▸ cash) cV r vu

theorem rigid_sender_bank_le_maximum (v : Price) (hp : Positive v)
    {b : ℝ} (mx : MaximalPotential v b)
    (K P Q : Finset G) (Y : Bills)
    (old : ExhaustivePair v (![K,P,Q] : Bills) Y) (miss : Y 0 ≠ K)
    (rigid : RigidOn v 2 ![K,P,Q]) (bQ : Accepts v 1 ![K,P,Q] 2) :
    val (v 0) K ≤ b := by
  by_contra! high
  have nB := fun g => (hp 1 g).le
  have nC := fun g => (hp 2 g).le
  let S := bankPool K
  have PP := bank_pool_old_complement K P Q old.fullX
  have pq := full_disjoint ![K,P,Q] old.fullX (i:=1) (j:=2) (by decide)
  have nnK := nonempty_receipts v hp _ old.fullX old.fairX 0
  have nnQ := nonempty_receipts v hp _ old.fullX old.fairX 2
  obtain ⟨hC,cHead⟩ := max_physical_head_exists (v 2) K nnK
  obtain ⟨hB,bHead⟩ := max_physical_head_exists (v 1) K nnK
  obtain ⟨f,ff,bill⟩ := bHead.1
  have b1 : hB ≤ val (v 1) P := bill ▸ old.fairX 1 0 f ff
  have b2 : hB ≤ val (v 1) Q := bill ▸ bQ 0 f ff
  have eqB : val (v 1) S = val (v 1) P + val (v 1) Q := by
    change val (v 1) (bankPool K) = _
    rw [←PP]; exact sum_union pq
  have half : 2*hB ≤ val (v 1) S := by linarith
  by_cases raw : ∃ D : Finset G, D ⊆ S ∧ D.Nonempty ∧ (S \ D).Nonempty ∧
                   hC ≤ val (v 2) D ∧ hC ≤ val (v 2) (S \ D)
  · obtain ⟨D,ds,dn,dr,pD,pE⟩ := raw
    exact strict_rigid_bank_no_raw_split v hp mx K P Q Y old miss high rigid D ds dn dr
      cHead.2 bHead.2 pD pE (TwoRow.chooser_floor (v 1) nB S hB (Or.inr half))
  · obtain ⟨a,amax⟩ := max_physical_head_exists (v 2) Q nnQ
    obtain ⟨q,qQ,hq⟩ := amax.1
    have keep : val (v 2) K < val (v 2) (Q.erase q) := hq ▸
      rigid_max_head_above_others v hp ![K,P,Q] 2 rigid amax 0 (by decide)
    have hCkeep : hC < val (v 2) (Q.erase q) :=
      (max_physical_head_le_whole _ nC cHead).trans_lt keep
    let D := insert q P
    let E := Q.erase q
    have ds : D ⊆ S := by
      intro g hm
      change g ∈ bankPool K
      rw [←PP]
      rcases mem_insert.mp hm with rfl | gp
      · exact mem_union_right _ qQ
      · exact mem_union_left _ gp
    have div : Disjoint D E := by
      refine disjoint_left.mpr ?_
      intro g gd ge
      rcases mem_insert.mp gd with rfl | hp
      · exact (mem_erase.mp ge).1 rfl
      · exact disjoint_left.mp pq hp (mem_erase.mp ge).2
    have deq : D ∪ E = S := by
      change D ∪ E = bankPool K
      rw [←PP]
      ext g
      by_cases eq : g=q
      · subst g; simp [D,E,qQ]
      · simp [D,E,eq]
    have se : S \ D = E := by
      rw [←deq]
      ext g
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h=>h.1.resolve_left h.2,fun h=>⟨Or.inr h,
        fun p=>disjoint_left.mp div p h⟩⟩
    have en : E.Nonempty := by
      by_contra n
      have empty := not_nonempty_iff_eq_empty.mp n
      change val (v 2) K < val (v 2) E at keep
      rw [empty,val_empty] at keep
      exact (not_lt_of_ge (val_nonneg _ nC K)) keep
    have missD : val (v 2) D < hC := by
      by_contra! dn
      exact raw ⟨D,ds,insert_nonempty _ _,se.symm ▸ en,dn,se.symm ▸ hCkeep.le⟩
    have Binc := val_mono (v 1) nB (subset_insert q P)
    have pd : Accepts v 1 ![K,D,E] 1 := by
      intro i g hg;fin_cases i
      · exact (old.fairX 1 0 g hg).trans Binc
      · exact val_erase_le _ nB _ _ hg
      · exact (head_mono (v 1) nB (erase_subset q Q) g).trans
          ((old.fairX 1 2 g (mem_erase.mp hg).2).trans Binc)
    have pe : Accepts v 2 ![K,D,E] 2 := by
      intro i g hg;fin_cases i
      · exact (cHead.2 g hg).trans hCkeep.le
      · exact (val_erase_le _ nC _ _ hg).trans (missD.trans hCkeep).le
      · exact val_erase_le _ nC _ _ hg
    have different : E ≠ Q := fun e => (mem_erase.mp (e.symm ▸ qQ)).1 rfl
    exact strict_unique_bank_paid_cut_impossible v hp mx K P Q D E Y old miss
      high (full_from_bank_pool div deq) different pd pe

end AllocationTheory.AllInventory
