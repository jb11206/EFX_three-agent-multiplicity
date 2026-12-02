import MinimumMultiplicity.AllocationTheory.RigidLeaf

namespace AllocationTheory.AllInventory

open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

theorem double_board_has_lateral_arrow (v : Price) (hp : Positive v)
    {b₀ b₁ : ℝ} (m₀ : MaximalPotential v b₀)
    (m₁ : MaximalPotential (rowPrice (Equiv.swap 0 1) v) b₁)
    (K P Q : Finset G) (Y : Bills)
    (old : ExhaustivePair v (![K,P,Q] : Bills) Y)
    (noc : NoCommonPackets ![K,P,Q] Y)
    (a₀ : AttainsQuote v 0 ![K,P,Q] b₀)
    (a₁ : AttainsQuote v 1 ![K,P,Q] b₁) :
    RigidOn v 2 ![K,P,Q] ∧
    ((Accepts v 0 ![K,P,Q] 2 ∧ ¬ Accepts v 0 ![K,P,Q] 1 ∧ Accepts v 1 ![K,P,Q] 0) ∨
     (Accepts v 1 ![K,P,Q] 2 ∧ ¬ Accepts v 1 ![K,P,Q] 0 ∧ Accepts v 0 ![K,P,Q] 1)) := by
  classical
  have rig : RigidOn v 2 ![K,P,Q] := by
    intro j j₂ ac
    apply no_common_three_flexible hp old noc
    intro i
    fin_cases i
    · exact attains_flexible a₀
    · exact attains_flexible a₁
    · exact ⟨j,j₂,ac⟩
  refine ⟨rig,?_⟩
  by_cases ba : Accepts v 1 ![K,P,Q] 0
  · have ab : ¬ Accepts v 0 ![K,P,Q] 1 := fun q =>
      no_common_reciprocal hp old noc 0 1 (by decide) q ba
    obtain ⟨i,iz,a⟩ := attains_flexible a₀
    have e : i = 2 := by fin_cases i <;> first | rfl | contradiction
    exact Or.inl ⟨e ▸ a,ab,ba⟩
  · have ab : Accepts v 0 ![K,P,Q] 1 := by
      by_contra no
      exact no_double_pure_fork_at_maxima v hp m₀ m₁ K P Q Y old noc rig a₀ a₁ no ba
    obtain ⟨j,ji,b⟩ := attains_flexible a₁
    have e : j = 2 := by fin_cases j <;> first | rfl | contradiction
    exact Or.inr ⟨e ▸ b,ba,ab⟩

theorem unique_paid_leaf_cut_impossible (v : Price) (hp : Positive v)
    {b : ℝ} (mx : MaximalPotential v b)
    (K P Q U V : Finset G) (Y : Bills)
    (old : ExhaustivePair v (![K,P,Q] : Bills) Y)
    (miss : ∀ i, Y i ≠ K) (floor : b ≤ val (v 0) K) (cheap : val (v 0) P < b)
    (new : Full (![K,U,V] : Bills)) (nu : ¬ Q ⊆ U) (nv : ¬ Q ⊆ V)
    (au : Accepts v 1 ![K,U,V] 1) (av : Accepts v 2 ![K,U,V] 2) :
    False := by
  obtain ⟨o,oo⟩ := nonempty_receipts v hp _ old.fullX old.fairX 0
  have avoid (T : Finset G) (d : Disjoint T K) (nq : ¬ Q ⊆ T)
      (Z : Finset G) (listed : BankListed K {(P,Q)} Z) (hi : b < val (v 0) Z) :
      ¬ Z ⊆ T := by
    rcases listed with rfl | ⟨J,m,e⟩
    · exact fun sub => disjoint_left.mp d (sub oo) oo
    · have eq : J = (P,Q) := mem_singleton.mp m
      subst J
      rcases e with rfl | rfl
      · exact False.elim ((not_lt_of_ge cheap.le) hi)
      · exact nq
  have dU := full_disjoint ![K,U,V] new (i:=1) (j:=0) (by decide)
  have dV := full_disjoint ![K,U,V] new (i:=2) (j:=0) (by decide)
  have cat := unique_bank_coseats v K P Q Y miss old.exhaust
  have fx := stable_seat_with_coseat_catalogue v hp mx
    (old.no_repeat_zero (Ne.symm (miss 0))) K U V new floor au av
    _ cat (avoid U dU nu) (avoid V dV nv)
  rcases old.exhaust _ new fx with x | y
  · have e : V = Q := congrFun x 2
    exact nv (e ▸ Subset.rfl)
  · exact miss 0 (congrFun y 0).symm

theorem rigid_leaf_forces_donation_fee (v : Price) (hp : Positive v)
    {b : ℝ} (mx : MaximalPotential v b)
    (K P Q : Finset G) (Y : Bills)
    (old : ExhaustivePair v (![K,P,Q] : Bills) Y) (miss : ∀ i, Y i ≠ K)
    (floor : b ≤ val (v 0) K) (cheap : val (v 0) P < b)
    (rigid : RigidOn v 2 ![K,P,Q]) (q : G) (qQ : q ∈ Q)
    (retained : MaxPhysicalHead (v 2) Q (val (v 2) (Q.erase q))) :
    ∃ g ∈ insert q P, val (v 2) (Q.erase q) < val (v 2) ((insert q P).erase g) := by
  by_contra! no
  let U := insert q P
  let V := Q.erase q
  have pq := full_disjoint ![K,P,Q] old.fullX (i:=1) (j:=2) (by decide)
  have di : Disjoint U V := by
    refine disjoint_left.mpr ?_
    intro z zu zv
    rcases mem_insert.mp zu with rfl | zp
    · exact (mem_erase.mp zv).1 rfl
    · exact disjoint_left.mp pq zp (mem_erase.mp zv).2
  have join : U ∪ V = P ∪ Q := by
    ext z
    by_cases hz : z = q
    · subst z; simp [U,V,qQ]
    · simp [U,V,hz]
  have new := full_from_bank_pool di (join.trans (bank_pool_old_complement K P Q old.fullX))
  have more := rigid_max_head_above_others v hp ![K,P,Q] 2 rigid retained 0 (by decide)
  have nV : V.Nonempty := by
    by_contra nov
    have ez := not_nonempty_iff_eq_empty.mp nov
    change val (v 2) K < val (v 2) V at more
    rw [ez,val_empty] at more
    exact (not_lt_of_ge (val_nonneg _ (fun x => (hp 2 x).le) K)) more
  have Cn : ¬ Q ⊆ V := fun S => (mem_erase.mp (S qQ)).1 rfl
  have Bn : ¬ Q ⊆ U := by
    intro S
    obtain ⟨g,gg⟩ := nV
    exact disjoint_left.mp di (S (mem_erase.mp gg).2) gg
  have Binc : val (v 1) P ≤ val (v 1) U := val_mono _ (fun x => (hp 1 x).le) (subset_insert _ _)
  have ba : Accepts v 1 ![K,U,V] 1 := by
    intro i g hg;fin_cases i
    · exact (old.fairX 1 0 g hg).trans Binc
    · exact val_erase_le _ (fun x => (hp 1 x).le) _ _ hg
    · have mono := head_mono (v 1) (fun x => (hp 1 x).le) (erase_subset q Q) g
      exact mono.trans ((old.fairX 1 2 g (mem_erase.mp hg).2).trans Binc)
  have ca : Accepts v 2 ![K,U,V] 2 := by
    intro i g hg;fin_cases i
    · exact (val_erase_le _ (fun x => (hp 2 x).le) _ _ hg).trans more.le
    · exact no g hg
    · exact val_erase_le _ (fun x => (hp 2 x).le) _ _ hg
  exact unique_paid_leaf_cut_impossible v hp mx K P Q U V Y old miss
    floor cheap new Bn Cn ba ca

theorem rigid_path_no_triangle (v : Price) (hp : Positive v)
    {b : ℝ} (mx : MaximalPotential v b)
    (K P Q : Finset G) (Y : Bills)
    (old : ExhaustivePair v (![K,P,Q] : Bills) Y) (miss : ∀ i, Y i ≠ K)
    (floor : b ≤ val (v 0) K) (cheap : val (v 0) P < b)
    (rigid : RigidOn v 2 ![K,P,Q]) {hC hB : ℝ}
    (cHead : MaxPhysicalHead (v 2) K hC) (bHead : MaxPhysicalHead (v 1) K hB) :
    (∃ D : Finset G, D ⊆ bankPool K ∧ D.Nonempty ∧ (bankPool K \ D).Nonempty ∧
      hC ≤ val (v 2) D ∧ hC ≤ val (v 2) (bankPool K \ D)) ∧
    val (v 1) (P ∪ Q) < 2 * hB ∧ ¬ Accepts v 1 ![K,P,Q] 2 := by
  have pq := full_disjoint ![K,P,Q] old.fullX (i:=1) (j:=2) (by decide)
  have PP := bank_pool_old_complement K P Q old.fullX
  have nq := nonempty_receipts v hp _ old.fullX old.fairX 2
  obtain ⟨r,m⟩ := max_physical_head_exists (v 2) Q nq
  obtain ⟨q,qQ,hq⟩ := m.1
  have retained : MaxPhysicalHead (v 2) Q (val (v 2) (Q.erase q)) := hq.symm ▸ m
  have above := rigid_max_head_above_others v hp ![K,P,Q] 2 rigid retained 0 (by decide)
  obtain ⟨g,gg,veto⟩ := rigid_leaf_forces_donation_fee v hp mx K P Q Y old miss
    floor cheap rigid q qQ retained
  let D := insert q P
  have ds : D ⊆ bankPool K := by
    intro x h
    rw [←PP]
    rcases mem_insert.mp h with rfl | xp
    · exact mem_union_right _ qQ
    · exact mem_union_left _ xp
  have dr : bankPool K \ D = Q.erase q := by
    rw [← PP]
    ext x
    by_cases qx : x=q
    · subst x; simp [D]
    · have off : x ∈ Q → x ∉ P := fun t p => disjoint_left.mp pq p t
      simp only [D,mem_sdiff,mem_union,mem_insert,mem_erase,qx,false_or]
      exact ⟨fun h=>⟨qx,h.1.resolve_left h.2⟩,fun h=>⟨Or.inr h.2,off h.2⟩⟩
  have nR : (Q.erase q).Nonempty := by
    by_contra hn
    have e := not_nonempty_iff_eq_empty.mp hn
    rw [e,val_empty] at above
    exact (not_lt_of_ge (val_nonneg _ (fun x => (hp 2 x).le) K)) above
  have hcK := max_physical_head_le_whole _ (fun g => (hp 2 g).le) cHead
  have pD : hC ≤ val (v 2) D := hcK.trans
    (above.le.trans (veto.le.trans (val_erase_le _ (fun x => (hp 2 x).le) _ _ gg)))
  have pE : hC ≤ val (v 2) (bankPool K \ D) := dr.symm ▸ hcK.trans above.le
  refine ⟨⟨D,ds,insert_nonempty _ _,dr.symm ▸ nR,pD,pE⟩,?_,?_⟩
  · by_contra! both
    have sum : 2*hB ≤ val (v 1) (bankPool K) := PP ▸ both
    exact unique_rigid_leaf_forbids_raw v hp mx K P Q Y old miss floor cheap rigid D
      ds (insert_nonempty _ _) (dr.symm ▸ nR) cHead.2 bHead.2 pD pE
      (TwoRow.chooser_floor (v 1) (fun g => (hp 1 g).le) _ _ (Or.inr sum))
  · intro ac
    have sum : val (v 1) (bankPool K) = val (v 1) P + val (v 1) Q := by
      rw [←PP]; exact sum_union pq
    obtain ⟨z,zk,he⟩ := bHead.1
    have hP : hB ≤ val (v 1) P := he ▸ old.fairX 1 0 z zk
    have hQ : hB ≤ val (v 1) Q := he ▸ ac 0 z zk
    have both : 2*hB ≤ val (v 1) (bankPool K) := by linarith
    exact unique_rigid_leaf_forbids_raw v hp mx K P Q Y old miss floor cheap rigid D
      ds (insert_nonempty _ _) (dr.symm ▸ nR) cHead.2 bHead.2 pD pE
      (TwoRow.chooser_floor (v 1) (fun g => (hp 1 g).le) _ _ (Or.inr both))

end AllocationTheory.AllInventory
