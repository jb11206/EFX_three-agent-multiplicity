import MinimumMultiplicity.AllocationTheory.ExactSender

namespace AllocationTheory.AllInventory

open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

theorem one_old_crossing {F Q U V S : Finset G}
    (c : CrossingScalar.Cross F Q U V) (cover : F ∪ Q = S) :
    ManyCrossing.CrossFamily S {(F,Q)} U V := by
  refine ⟨c.separate,c.full.trans cover,?_⟩
  intro T h
  have eq := mem_singleton.mp h
  subst T
  exact ⟨c.dx,c.dy,c.ex,c.ey⟩

theorem physical_single_swap_cross (Q F : Finset G) (d : Disjoint Q F)
    (q f : G) (qQ : q ∈ Q) (fF : f ∈ F)
    (nQ : (Q.erase q).Nonempty) (nF : (F.erase f).Nonempty) :
    CrossingScalar.Cross Q F (insert f (Q.erase q)) (insert q (F.erase f)) := by
  let D := insert f (Q.erase q)
  let E := insert q (F.erase f)
  have qNotF : q ∉ F := fun h => disjoint_left.mp d qQ h
  have fNotQ : f ∉ Q := fun h => disjoint_left.mp d h fF
  have distinct : q ≠ f := fun h => qNotF (h.symm ▸ fF)
  have de : Disjoint D E := by
    refine disjoint_left.mpr ?_
    intro g gd ge
    rcases mem_insert.mp gd with hf | hd
    · subst g
      rcases mem_insert.mp ge with e | e
      · exact distinct e.symm
      · exact (mem_erase.mp e).1 rfl
    · rcases mem_insert.mp ge with e | e
      · subst g
        exact (mem_erase.mp hd).1 rfl
      · exact disjoint_left.mp d (mem_erase.mp hd).2 (mem_erase.mp e).2
  have cut : D ∪ E = Q ∪ F := by
    ext g
    by_cases h : g=q
    · subst g; simp [D,E,qQ]
    by_cases h' : g=f
    · subst g; simp [D,E,fF]
    · simp [D,E,h,h']
  obtain ⟨x,xx⟩ := nQ
  obtain ⟨y,yy⟩ := nF
  exact ⟨de,cut,
    ⟨x,mem_inter.mpr ⟨mem_insert_of_mem xx,(mem_erase.mp xx).2⟩⟩,
    ⟨f,mem_inter.mpr ⟨mem_insert_self _ _,fF⟩⟩,
    ⟨q,mem_inter.mpr ⟨mem_insert_self _ _,qQ⟩⟩,
    ⟨y,mem_inter.mpr ⟨mem_insert_of_mem yy,(mem_erase.mp yy).2⟩⟩⟩

theorem cheaper_replace_preserves_heads (w : G → ℝ) (P T : Finset G)
    (q f : G) (qq : q ∈ P) (fo : f ∉ P) (cheap : w f ≤ w q)
    (old : TwoRow.Pays w T P) : TwoRow.Pays w T (insert f (P.erase q)) := by
  intro g mg
  by_cases gf : g=f
  · subst g
    have n : f ∉ P.erase q := fun h => fo (mem_erase.mp h).2
    simpa [n] using old q qq
  · have gp : g ∈ P.erase q := (mem_insert.mp mg).resolve_left gf
    have gp0 := (mem_erase.mp gp).2
    have gq := (mem_erase.mp gp).1
    have nf : f ∉ (P.erase g).erase q :=
      fun h => fo (mem_erase.mp (mem_erase.mp h).2).2
    have nq : q ∈ P.erase g := mem_erase.mpr ⟨Ne.symm gq,qq⟩
    change val w ((insert f (P.erase q)).erase g) ≤ val w T
    rw [erase_insert_of_ne (Ne.symm gf),erase_right_comm, val_insert w f _ nf]
    have eq := val_erase w q (P.erase g) nq
    have h := old g gp0
    change val w (P.erase g) ≤ val w T at h
    linarith

theorem rigid_crossed_c_budget (v : Price) (hp : Positive v)
    {b : ℝ} (mx : MaximalPotential v b)
    (K Q F : Finset G) (Y : Bills)
    (old : ExhaustivePair v (![K,Q,F] : Bills) Y) (miss : ∀ i, Y i ≠ K)
    (floor : b ≤ val (v 0) K) (rigid : RigidOn v 1 ![K,Q,F])
    (alt : Accepts v 2 ![K,Q,F] 1) (q f : G) (qQ : q ∈ Q) (fF : f ∈ F)
    (nF : (F.erase f).Nonempty) (nQ : (Q.erase q).Nonempty)
    (qmax : MaxPhysicalHead (v 1) Q (val (v 1) (Q.erase q))) :
    val (v 1) (F.erase f) + v 1 q ≤ val (v 1) (Q.erase q) := by
  by_contra! excess
  have d := full_disjoint ![K,Q,F] old.fullX (i:=1) (j:=2) (by decide)
  have nn1 := fun g => (hp 1 g).le
  let H := val (v 1) (Q.erase q)
  have extra : H < val (v 1) (Q.erase q) + v 1 f := by
    change val (v 1) (Q.erase q) < _
    linarith [hp 1 f]
  obtain ⟨U,V,c,hu,hv⟩ := CrossingScalar.exchangeStart (v 1)
    Q F d q f qQ fF nQ nF H extra excess
  have rest := bank_pool_old_complement K Q F old.fullX
  have cf := one_old_crossing c rest
  have Fcheap : val (v 1) F < H :=
    rigid_max_head_above_others v hp ![K,Q,F] 1 rigid qmax 2 (by decide)
  have Kcheap : val (v 1) K < H :=
    rigid_max_head_above_others v hp ![K,Q,F] 1 rigid qmax 0 (by decide)
  obtain ⟨e,em⟩ := max_physical_head_exists (v 2) K
    (nonempty_receipts v hp _ old.fullX old.fairX 0)
  obtain ⟨x,xK,eq⟩ := em.1
  have feeQ : e ≤ val (v 2) Q := eq ▸ alt 0 x xK
  have feeF : e ≤ val (v 2) F := eq ▸ old.fairX 2 0 x xK
  have cover : ∀ T ∈ ({(Q,F)} : Finset (Finset G × Finset G)),
      T.1 ∪ T.2 = bankPool K := by
    intro T ht
    have e := mem_singleton.mp ht
    subst T
    exact rest
  have oHeads : ∀ T ∈ ({(Q,F)} : Finset (Finset G × Finset G)),
      (∀ g ∈ T.1, val (v 1) (T.1.erase g) ≤ H) ∧
      (∀ g ∈ T.2, val (v 1) (T.2.erase g) ≤ H) := by
    intro T ht
    have e := mem_singleton.mp ht
    subst T
    exact ⟨qmax.2,fun g hg => (val_erase_le _ nn1 _ _ hg).trans Fcheap.le⟩
  have bh : ∀ g ∈ K, val (v 1) (K.erase g) ≤ H :=
    fun g hg => (val_erase_le _ nn1 _ _ hg).trans Kcheap.le
  exact crossing_bank_coseat_catalogue_contradiction v hp mx
    (old.no_repeat_zero (Ne.symm (miss 0))) K U V Q F
    (nonempty_receipts v hp _ old.fullX old.fairX 0)
    {(Q,F)} cf cover H e hu hv oHeads bh em.2 d rest feeQ feeF floor
    (unique_bank_coseats v K Q F Y miss old.exhaust)

theorem rigid_crossed_leaf_minimum (v : Price) (hp : Positive v)
    {b : ℝ} (mx : MaximalPotential v b)
    (K Q F : Finset G) (Y : Bills)
    (old : ExhaustivePair v (![K,Q,F] : Bills) Y) (miss : ∀ i, Y i ≠ K)
    (floor : b ≤ val (v 0) K) (rigid : RigidOn v 1 ![K,Q,F])
    (alt : Accepts v 2 ![K,Q,F] 1) (q f : G) (qQ : q ∈ Q) (fF : f ∈ F)
    (nF : (F.erase f).Nonempty) (nQ : (Q.erase q).Nonempty)
    (qmax : MaxPhysicalHead (v 1) Q (val (v 1) (Q.erase q))) :
    v 2 q < v 2 f := by
  by_contra! less
  let D := insert f (Q.erase q)
  let E := insert q (F.erase f)
  let H := val (v 1) (Q.erase q)
  have nn1 := fun g => (hp 1 g).le
  have nn2 := fun g => (hp 2 g).le
  have qf := full_disjoint ![K,Q,F] old.fullX (i:=1) (j:=2) (by decide)
  have fQ : f ∉ Q := fun ff => disjoint_left.mp qf ff fF
  have qF : q ∉ F := fun ff => disjoint_left.mp qf qQ ff
  have cross := one_old_crossing (physical_single_swap_cross Q F qf q f qQ fF nQ nF)
    (bank_pool_old_complement K Q F old.fullX)
  have full : Full (![K,D,E] : Bills) := full_from_bank_pool cross.separate cross.full
  have Ccash : H ≤ val (v 1) D :=
    val_mono _ nn1 (subset_insert f (Q.erase q))
  have Cbank : val (v 1) K < H :=
    rigid_max_head_above_others v hp ![K,Q,F] 1 rigid qmax 0 (by decide)
  have Cfull : val (v 1) F < H :=
    rigid_max_head_above_others v hp ![K,Q,F] 1 rigid qmax 2 (by decide)
  obtain ⟨HF,hm⟩ := max_physical_head_exists (v 1) F
    (nonempty_receipts v hp _ old.fullX old.fairX 2)
  obtain ⟨t,tF,teq⟩ := hm.1
  have nt : (F.erase t).Nonempty := by
    obtain ⟨x,hx⟩ := nF
    by_cases ft : f=t
    · exact ⟨x,ft ▸ hx⟩
    · exact ⟨f,mem_erase.mpr ⟨ft,fF⟩⟩
  have cap := rigid_crossed_c_budget v hp mx K Q F Y old miss floor rigid alt
    q t qQ tF nt nQ qmax
  have maxbid : HF + v 1 q ≤ H := teq ▸ cap
  have Binc : val (v 2) F ≤ val (v 2) E := by
    change val (v 2) F ≤ val (v 2) (insert q (F.erase f))
    rw [val_insert _ _ _ (fun h => qF (mem_erase.mp h).2)]
    have eq := val_erase (v 2) f F fF
    linarith
  have Aguard : Accepts v 2 ![K,D,E] 2 := by
    intro i g hg;fin_cases i
    · exact (old.fairX 2 0 g hg).trans Binc
    · exact (cheaper_replace_preserves_heads (v 2) Q F q f qQ fQ less
        (old.fairX 2 1) g hg).trans Binc
    · exact val_erase_le _ nn2 _ _ hg
  have Cguard : Accepts v 1 ![K,D,E] 1 := by
    intro i g hg;fin_cases i
    · exact ((val_erase_le _ nn1 _ _ hg).trans Cbank.le).trans Ccash
    · exact val_erase_le _ nn1 _ _ hg
    · apply le_trans _ Ccash
      change g ∈ insert q (F.erase f) at hg
      change val (v 1) ((insert q (F.erase f)).erase g) ≤ H
      by_cases eq : g=q
      · subst g
        have nqf : q ∉ F.erase f := fun h => qF (mem_erase.mp h).2
        rw [erase_insert nqf]
        exact ((val_erase_le _ nn1 _ _ fF).trans Cfull.le)
      · have hb := (mem_insert.mp hg).resolve_left eq
        have qm : q ∉ (F.erase f).erase g :=
          fun h => qF (mem_erase.mp (mem_erase.mp h).2).2
        rw [erase_insert_of_ne (Ne.symm eq),val_insert _ _ _ qm]
        have e := (head_mono (v 1) nn1 (erase_subset f F) g).trans
          (hm.2 g (mem_erase.mp hb).2)
        linarith
  have w := cross.no_old_containment (Q,F) (mem_singleton_self _)
  have kD := full_disjoint ![K,D,E] full (i:=0) (j:=1) (by decide)
  have kE := full_disjoint ![K,D,E] full (i:=0) (j:=2) (by decide)
  obtain ⟨c,ck⟩ := nonempty_receipts v hp _ old.fullX old.fairX 0
  have ake (U : Finset G) (dis : Disjoint K U) (aq : ¬Q ⊆ U) (af : ¬F ⊆ U)
      (T : Finset G) (listed : BankListed K {(Q,F)} T) : ¬T ⊆ U := by
    rcases listed with rfl | ⟨J,t,e⟩
    · exact fun sub => disjoint_left.mp dis ck (sub ck)
    · have hJ : J = (Q,F) := mem_singleton.mp t
      subst J
      rcases e with rfl | rfl
      · exact aq
      · exact af
  have good := stable_seat_with_coseat_catalogue v hp mx
    (old.no_repeat_zero (Ne.symm (miss 0))) K D E full floor Cguard Aguard
    (BankListed K {(Q,F)}) (unique_bank_coseats v K Q F Y miss old.exhaust)
    (fun T h _ => ake D kD w.1 w.2.2.1 T h)
    (fun T h _ => ake E kE w.2.1 w.2.2.2 T h)
  rcases old.exhaust _ full good with x | y
  · have eq : D = Q := congrFun x 1
    have sub : Q ⊆ D := fun _ hx => by rwa [eq]
    exact w.1 sub
  · exact miss 0 (congrFun y 0).symm

end AllocationTheory.AllInventory
