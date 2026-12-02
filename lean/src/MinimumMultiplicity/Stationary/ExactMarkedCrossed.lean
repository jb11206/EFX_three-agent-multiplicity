import MinimumMultiplicity.AllocationTheory.CrossedLeafCash
import MinimumMultiplicity.AllocationTheory.RigidCrossed
import MinimumMultiplicity.AllocationTheory.DoubleBoardWidth
import MinimumMultiplicity.AllocationTheory.RowPotentialPermute
import MinimumMultiplicity.AllocationTheory.StableSeatAll
import MinimumMultiplicity.AllocationTheory.UniqueDoubleBoard
import MinimumMultiplicity.AllocationTheory.ReceiptTicketCore
import MinimumMultiplicity.AllocationTheory.RigidWidthBudget
import MinimumMultiplicity.AllocationTheory.ChartFees
import MinimumMultiplicity.AllocationTheory.ChartDoubleFloor
import MinimumMultiplicity.AllocationTheory.RotationTwinForward
namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

theorem stationary_exact_middle_finish (v : Price) (hp : Positive v)
    {b : ℝ} (mx : MaximalPotential v b)
    (P Q K : Finset G) (Y : Bills) (old : ExhaustivePair v (![P,Q,K] : Bills) Y)
    (missP : ∀ i,Y i≠P) (noK : Y 0≠K) (cost : b≤val (v 0) P)
    (newK : b<val (v 0) K) (rig : RigidOn v 1 ![P,Q,K])
    (grant : Accepts v 2 ![P,Q,K] 1) (pref : val (v 2) K≤val (v 2) Q)
    {p q f : G} (pP : p∈P) (qQ : q∈Q) (fK : f∈K)
    (nq : (Q.erase q).Nonempty) (nk : (K.erase f).Nonempty)
    (qm : MaxPhysicalHead (v 1) Q (val (v 1) (Q.erase q)))
    (pm : MaxPhysicalHead (v 1) P (val (v 1) (P.erase p)))
    (fm : MaxPhysicalHead (v 2) K (val (v 2) (K.erase f)))
    (fee : val (v 1) (Q.erase q)<val (v 1) (P.erase p)+v 1 q)
    (short : val (v 2) (P∪Q)<2*val (v 2) (K.erase f)) : False := by
  have pk : P≠K := (receipt_injective v hp _ old.fullX old.fairX).ne (by decide : (0:Agent)≠2)
  have hd := crossed_leaf_heads_dominate v hp mx P Q K Y old pk noK newK rig q qQ qm pm fee fm short
  have lo := rigid_crossed_leaf_minimum v hp mx P Q K Y old missP cost rig grant q f qQ fK nk nq qm
  exact (not_lt_of_ge pref) (crossed_whole_leaf_strict (v 2) K Q f q fK qQ hd lo)

theorem stationary_sole_donor_fee (v : Price) (hp : Positive v) {b : ℝ}
    (mx : RowPotential v 0 b) (K P Q : Finset G) (Y : Bills)
    (old : ExhaustivePair v (![K,P,Q] : Bills) Y) (exactK : val (v 0) K=b)
    (cheapP : val (v 0) P≤b) (cheapY : ∀ i, val (v 0) (Y i)≤b)
    (cross : ¬ P⊆Y 1) (rigid : RigidOn v 2 ![K,P,Q])
    {q : G} (qQ : q∈Q) (qm : MaxPhysicalHead (v 2) Q (val (v 2) (Q.erase q)))
    {a : ℝ} (pm : MaxPhysicalHead (v 2) P a) :
    val (v 2) (Q.erase q)<a+v 2 q := by
  classical
  by_contra! no
  let U:=insert q P
  let V:=Q.erase q
  have pq:=full_disjoint ![K,P,Q] old.fullX (i:=1) (j:=2) (by decide)
  have qP:q∉P:=fun z=>disjoint_left.mp pq z qQ
  have di:Disjoint U V:=by
    refine disjoint_left.mpr ?_
    intro z zu zv
    rcases mem_insert.mp zu with rfl|zp
    · exact (mem_erase.mp zv).1 rfl
    · exact disjoint_left.mp pq zp (mem_erase.mp zv).2
  have join:U∪V=P∪Q:=by
    ext z
    by_cases eq:z=q
    · subst z;simp [U,V,qQ]
    · simp [U,V,eq]
  have new:= full_from_bank_pool di (join.trans (bank_pool_old_complement K P Q old.fullX))
  have more:=rigid_max_head_above_others v hp ![K,P,Q] 2 rigid qm 0 (by decide)
  have moreP:=rigid_max_head_above_others v hp ![K,P,Q] 2 rigid qm 1 (by decide)
  have nV:V.Nonempty:=by
    by_contra n
    change val (v 2) K<val (v 2) V at more
    rw [not_nonempty_iff_eq_empty.mp n,val_empty] at more
    exact (not_lt_of_ge (val_nonneg _ (fun z=>(hp 2 z).le) K)) more
  have nv:¬Q⊆V:=fun h=>(mem_erase.mp (h qQ)).1 rfl
  have nu:¬Q⊆U:=by
    intro h
    obtain ⟨x,hx⟩:=nV
    exact disjoint_left.mp di (h (mem_erase.mp hx).2) hx
  have gain:val (v 1) P≤val (v 1) U:=val_mono _ (fun z=>(hp 1 z).le) (subset_insert _ _)
  have au:Accepts v 1 ![K,U,V] 1:=by
    intro i z hz;fin_cases i
    · exact (old.fairX 1 0 z hz).trans gain
    · exact val_erase_le _ (fun g=>(hp 1 g).le) _ _ hz
    · exact (head_mono (v 1) (fun g=>(hp 1 g).le) (erase_subset q Q) z).trans ((old.fairX 1 2 z (mem_erase.mp hz).2).trans gain)
  have bv:Accepts v 2 ![K,U,V] 2:=by
    intro i z hz;fin_cases i
    · exact (val_erase_le _ (fun g=>(hp 2 g).le) _ _ hz).trans more.le
    · exact (added_head_bound (v 2) P q qP pm z hz).trans (max_le moreP.le no)
    · exact val_erase_le _ (fun g=>(hp 2 g).le) _ _ hz
  let Listed:=fun s : Finset G=>s=Q ∨ val (v 0) s≤b
  have known:OnlyReceipts v Listed:=by
    intro Z zf ze i
    rcases old.exhaust _ zf ze with x|y
    · subst Z;fin_cases i
      · exact Or.inr exactK.le
      · exact Or.inr cheapP
      · exact Or.inl rfl
    · subst Z;exact Or.inr (cheapY i)
  have paid:=stable_receipt v hp 0 mx (![K,U,V] : Bills) new (by
    intro j ne;fin_cases j
    · contradiction
    · exact au
    · exact bv) exactK.ge Listed known (by
      intro j ne s hs listed
      rcases listed with eq|low
      · subst s;fin_cases j
        · contradiction
        · exact False.elim (nu hs)
        · exact False.elim (nv hs)
      · exact low)
  rcases old.exhaust _ new paid with x|y
  · have eq:V=Q:=congrFun x 2
    exact nv (eq ▸ Subset.rfl)
  · apply cross
    have e:U=Y 1:=congrFun y 1
    exact e ▸ subset_insert _ _

theorem stationary_exact_middle_physical (v : Price) (hp : Positive v)
    {b c : ℝ} (mx : MaximalPotential v b) (mc : RowPotential v 2 c)
    (P Q K S T : Finset G)
    (old : ExhaustivePair v (![P,Q,K] : Bills) ![S,T,K])
    (missP : ∀ i, (![S,T,K] : Bills) i≠P) (cross : ¬P⊆S)
    (cost : b≤val (v 0) P) (high : b<val (v 0) K)
    (ck : val (v 2) K=c) (pref : val (v 2) K≤val (v 2) Q)
    (rx : RigidOn v 1 ![P,Q,K]) (ry : RigidOn v 2 ![S,T,K])
    (grant : Accepts v 2 ![P,Q,K] 1) : False := by
  obtain ⟨_,fp⟩:=max_physical_head_exists (v 2) K (nonempty_receipts v hp _ old.fullX old.fairX 2)
  obtain ⟨f,fK,fe⟩:=fp.1
  have fm:MaxPhysicalHead (v 2) K (val (v 2) (K.erase f)):=fe.symm ▸ fp
  obtain ⟨_,pp⟩:=max_physical_head_exists (v 1) P (nonempty_receipts v hp _ old.fullX old.fairX 0)
  obtain ⟨p,pP,pe⟩:=pp.1
  have pm:MaxPhysicalHead (v 1) P (val (v 1) (P.erase p)):=pe.symm ▸ pp
  obtain ⟨_,qq⟩:=max_physical_head_exists (v 1) Q (nonempty_receipts v hp _ old.fullX old.fairX 1)
  obtain ⟨q,qQ,qe⟩:=qq.1
  have qm:MaxPhysicalHead (v 1) Q (val (v 1) (Q.erase q)):=qe.symm ▸ qq
  have kf:=max_physical_head_le_whole _ (fun g=>(hp 2 g).le) fm
  have cs:=rigid_max_head_above_others v hp ![S,T,K] 2 ry fm 0 (by decide)
  have ct:=rigid_max_head_above_others v hp ![S,T,K] 2 ry fm 1 (by decide)
  change val (v 2) S<val (v 2) (K.erase f) at cs
  change val (v 2) T<val (v 2) (K.erase f) at ct
  have eq:P∪Q=S∪T:=(bank_pool_old_complement K P Q (rotated_kqf_full P Q K old.fullX)).trans
    (bank_pool_old_complement K S T (rotated_kqf_full S T K old.fullY)).symm
  have short:val (v 2) (P∪Q)<2*val (v 2) (K.erase f):=by
    have sd : Disjoint S T:=full_disjoint ![S,T,K] old.fullY (i:=0) (j:=1) (by decide)
    have se : val (v 2) (S∪T)=val (v 2) S+val (v 2) T:=sum_union sd
    rw [eq,se]; linarith
  have pq : Disjoint P Q:=full_disjoint ![P,Q,K] old.fullX (i:=0) (j:=1) (by decide)
  have cheap:val (v 2) P≤c:=by
    have peq:val (v 2) (P∪Q)=val (v 2) P+val (v 2) Q:=sum_union pq
    have h:=short;rw [peq] at h
    linarith
  have cy:∀i,val (v 2) ((![S,T,K] : Bills) i)≤c:=by
    intro i;fin_cases i
    · exact cs.le.trans (kf.trans ck.le)
    · exact ct.le.trans (kf.trans ck.le)
    · exact ck.le
  let r:=@leafRotation
  let w:=rowPrice r v
  have xx:reorder (![P,Q,K] : Bills) r=![K,P,Q]:=by funext j;fin_cases j <;> rfl
  have yy:reorder (![S,T,K] : Bills) r=![K,S,T]:=by funext j;fin_cases j <;> rfl
  have old':ExhaustivePair w (![K,P,Q] : Bills) ![K,S,T]:=by
    rw [←xx,←yy];exact old.relabel r
  have rc:RowPotential w 0 c:=(row_potential_reprice v r 0 c).mpr mc
  have rr:RigidOn w 2 ![K,P,Q]:=xx ▸ (rigid_rotate_iff v r ![P,Q,K] 2).mpr rx
  have cy':∀i,val (w 0) ((![K,S,T] : Bills) i)≤c:=by
    intro i;rw [←yy]; exact cy (r i)
  have fee:=stationary_sole_donor_fee w (fun i=>hp (r i)) rc K P Q ![K,S,T] old' ck cheap cy' cross rr qQ qm pm
  have nq:(Q.erase q).Nonempty:=by
    have h:=rigid_max_head_above_others v hp ![P,Q,K] 1 rx qm 0 (by decide)
    change val (v 1) P<val (v 1) (Q.erase q) at h
    by_contra n;rw [not_nonempty_iff_eq_empty.mp n,val_empty] at h
    exact (not_lt_of_ge (val_nonneg _ (fun g=>(hp 1 g).le) P)) h
  have nk:(K.erase f).Nonempty:=by
    by_contra n;rw [not_nonempty_iff_eq_empty.mp n,val_empty] at cs
    exact (not_lt_of_ge (val_nonneg _ (fun g=>(hp 2 g).le) S)) cs
  have noK : S≠K := (receipt_injective v hp _ old.fullY old.fairY).ne (by decide : (0:Agent)≠2)
  exact stationary_exact_middle_finish v hp mx P Q K ![S,T,K] old missP noK cost high rx grant pref pP qQ fK nq nk qm pm fm fee short

theorem stationary_pair_head_cap (v : Price) (hp : Positive v) {X Y : Bills}
    (old : ExhaustivePair v X Y) (i : Agent) {b : ℝ} (mx : RowPotential v i b)
    (fresh : ∀g∈X i,(X i).erase g≠Y i) :
    ∀ j g, g∈X j → val (v i) ((X j).erase g)≤b := by
  intro j g hg
  by_cases eq : i=j
  · subst j
    exact fresh_own_head_below_row_potential v hp i X Y old.fullX old.fairX mx g hg (fresh g hg) old.exhaust
  · have third : ∀ (x y:Agent), ∃ z:Agent,x≠z ∧ y≠z:=by decide
    obtain ⟨o,io,jo⟩:=third i j
    exact foreign_head_below_row_potential v hp i j o eq io jo X old.fullX old.fairX mx g hg

theorem stationary_opposed_common_front (v : Price) (hp : Positive v)
    (P Q K S T : Finset G) {a b c : ℝ}
    (old : ExhaustivePair v (![P,Q,K] : Bills) ![S,T,K])
    (mA : RowPotential v 0 a) (mB : RowPotential v 1 b)
    (markA : AttainsQuote v 0 ![P,Q,K] a) (markC : AttainsQuote v 2 ![P,Q,K] c)
    (markB : AttainsQuote v 1 ![S,T,K] b)
    (miss : ∀ i, (![S,T,K] : Bills) i≠P) (pS : ¬P⊆S) (tQ : ¬T⊆Q) :
    RigidOn v 1 ![P,Q,K] ∧ val (v 1) K<b ∧ val (v 1) P<b ∧
    b<val (v 1) Q ∧ Accepts v 1 ![S,T,K] 0 ∧ val (v 0) T<a := by
  let X:Bills:=![P,Q,K]
  let Y:Bills:=![S,T,K]
  have noX (r:Equiv.Perm Agent) : reorder X r≠Y:=by
    intro e
    have z:=congrFun e (r.symm 0)
    have w:reorder X r (r.symm 0)=P:=by simp [X,reorder]
    exact miss _ (z.symm.trans w)
  have noY (r:Equiv.Perm Agent) : reorder Y r≠X:=by
    intro e
    exact miss (r 0) (congrFun e 0)
  have rig : RigidOn v 1 X:=by
    intro j ne ac
    apply different_partition_three_flexible hp old noX
    intro i;fin_cases i
    · exact attains_flexible markA
    · exact ⟨j,ne,ac⟩
    · exact attains_flexible markC
  have headsB:=stationary_pair_head_cap v hp old 1 mB (by
    intro g hg eq
    apply tQ; change Q.erase g=T at eq;rw [←eq];exact erase_subset _ _)
  obtain ⟨h,hq⟩:=max_physical_head_exists (v 1) Q (nonempty_receipts v hp _ old.fullX old.fairX 1)
  obtain ⟨q,qQ,qe⟩:=hq.1
  have small : h≤b:=qe ▸ headsB 1 q qQ
  have kp:val (v 1) K<b:=(rigid_max_head_above_others v hp X 1 rig hq 2 (by decide)).trans_le small
  have pp:val (v 1) P<b:=(rigid_max_head_above_others v hp X 1 rig hq 0 (by decide)).trans_le small
  obtain ⟨j,ne,ac,jb⟩:=markB
  have j0:j=0:=by
    fin_cases j
    · rfl
    · contradiction
    · exact False.elim ((not_le_of_gt kp) (jb ▸ min_le_right _ _))
  subst j
  have bS:b≤val (v 1) S:=jb ▸ min_le_right _ _
  have bT:b≤val (v 1) T:=jb ▸ min_le_left _ _
  have headsA:=stationary_pair_head_cap v hp old.swap 0 mA (by
    intro g hg eq;apply pS;change S.erase g=P at eq;rw [←eq];exact erase_subset _ _)
  have aT:val (v 0) T<a:=by
    by_contra! hi
    have alt:Accepts v 0 Y 1:=fun r g hg=>(headsA r g hg).trans hi
    exact different_partition_reciprocal hp old.swap noY 1 0 (by decide) ac alt
  have eq:P∪Q=S∪T:=(bank_pool_old_complement K P Q (rotated_kqf_full P Q K old.fullX)).trans
    (bank_pool_old_complement K S T (rotated_kqf_full S T K old.fullY)).symm
  have dp:Disjoint P Q:=full_disjoint X old.fullX (i:=0) (j:=1) (by decide)
  have ds:Disjoint S T:=full_disjoint Y old.fullY (i:=0) (j:=1) (by decide)
  have pe:val (v 1) (P∪Q)=val (v 1) P+val (v 1) Q:=sum_union dp
  have se:val (v 1) (S∪T)=val (v 1) S+val (v 1) T:=sum_union ds
  rw [eq,se] at pe
  exact ⟨rig,kp,pp,by linarith,ac,aT⟩
theorem stationary_exact_front (v : Price) (hp : Positive v) (gen : ∀i,DistinctRow (v i))
    (P Q K S T : Finset G) {a b c : ℝ}
    (old : ExhaustivePair v (![P,Q,K] : Bills) ![S,T,K])
    (mA : RowPotential v 0 a) (mB : RowPotential v 1 b) (mC : RowPotential v 2 c)
    (markA : AttainsQuote v 0 ![P,Q,K] a) (markC : AttainsQuote v 2 ![P,Q,K] c)
    (markB : AttainsQuote v 1 ![S,T,K] b) (ck: val (v 2) K=c)
    (miss : ∀ i, (![S,T,K] : Bills) i≠P) (pS : ¬P⊆S) (tQ : ¬T⊆Q) :
    RigidOn v 1 ![P,Q,K] ∧ a≤val (v 0) P ∧ val (v 0) K<a ∧ c<val (v 2) P ∧
    b<val (v 1) Q ∧ Accepts v 2 ![P,Q,K] 0 := by
  let X:Bills:=![P,Q,K]
  let Y:Bills:=![S,T,K]
  obtain ⟨rig,kB,pB,highB,bGrant,aT⟩:=stationary_opposed_common_front v hp P Q K S T old mA mB markA markC markB miss pS tQ
  have noX (r:Equiv.Perm Agent) : reorder X r≠Y:=by
    intro e
    have z:=congrFun e (r.symm 0)
    have w:reorder X r (r.symm 0)=P:=by simp [X,reorder]
    exact miss _ (z.symm.trans w)
  have noY (r:Equiv.Perm Agent) : reorder Y r≠X:=fun e=>miss (r 0) (congrFun e 0)
  have pk:P≠K:=(receipt_injective v hp X old.fullX old.fairX).ne (by decide:(0:Agent)≠2)
  have qk:Q≠K:=(receipt_injective v hp X old.fullX old.fairX).ne (by decide:(1:Agent)≠2)
  let r:=flip12
  let w:=rowPrice r v
  have wx:reorder X r=(![P,K,Q] : Bills):=by funext i;fin_cases i <;> rfl
  have old':ExhaustivePair w ![P,K,Q] (reorder Y r):=wx ▸ old.relabel r
  have ma:MaximalPotential v a:=(row_zero_is_maximal v a).mp mA
  have wm:MaximalPotential w a:=maximum_swap_outsiders v ma
  have wr:RigidOn w 2 ![P,K,Q]:=wx ▸ (rigid_rotate_iff v r X 2).mpr rig
  have miss' : ∀j,(reorder Y r) j≠P:=fun j=>miss (r j)
  obtain ⟨j,ne,ac,f⟩:=markA
  have ap : a≤val (v 0) P:=f ▸ min_le_left _ _
  fin_cases j
  · contradiction
  · change min (val (v 0) P) (val (v 0) Q)=a at f
    have aq:a≤val (v 0) Q:=f ▸ min_le_right _ _
    have eq:P∪Q=S∪T:=(bank_pool_old_complement K P Q (rotated_kqf_full P Q K old.fullX)).trans
      (bank_pool_old_complement K S T (rotated_kqf_full S T K old.fullY)).symm
    have dp:Disjoint P Q:=full_disjoint X old.fullX (i:=0) (j:=1) (by decide)
    have ds:Disjoint S T:=full_disjoint Y old.fullY (i:=0) (j:=1) (by decide)
    have pe:val (v 0) (P∪Q)=val (v 0) P+val (v 0) Q:=sum_union dp
    have se:val (v 0) (S∪T)=val (v 0) S+val (v 0) T:=sum_union ds
    rw [eq,se] at pe
    have highS:a<val (v 0) S:=by linarith
    have cap:=row_one_outsider_price_cap v hp 0 2 1 (by decide) (by decide) (by decide) Y old.fullY mA (old.fairY 1)
    have kc : val (v 0) K≤a:=cap.resolve_left (not_le_of_gt highS)
    have cheap:val (v 0) K<a:=lt_of_le_of_ne kc (by
      intro e
      rcases le_total (val (v 0) P) (val (v 0) Q) with h|h
      · rw [min_eq_left h] at f;exact pk (gen 0 (f.trans e.symm))
      · rw [min_eq_right h] at f;exact qk (gen 0 (f.trans e.symm)))
    have pn:=nonempty_receipts v hp X old.fullX old.fairX 0
    obtain ⟨z,zm⟩:=max_physical_head_exists (w 2) P pn
    obtain ⟨u,um⟩:=max_physical_head_exists (w 1) P pn
    have nQ:¬Accepts w 1 ![P,K,Q] 2:=(rigid_path_no_triangle w (fun i=>hp (r i)) wm P K Q (reorder Y r) old' miss' ap cheap wr zm um).2.2
    obtain ⟨l,cl,cg,hc⟩:=markC
    have l0:l=0:=by
      fin_cases l
      · rfl
      · exact False.elim (nQ (wx ▸ (rigid_accepts_row_rename v r X 1 2).mpr cg))
      · contradiction
    subst l
    have cp:c≤val (v 2) P:=hc ▸ min_le_right _ _
    have strict:c<val (v 2) P:=lt_of_le_of_ne cp (by intro e;exact pk (gen 2 (e.symm.trans ck.symm)))
    exact ⟨rig,ap,cheap,strict,highB,cg⟩
  · change min (val (v 0) P) (val (v 0) K)=a at f
    obtain ⟨l,cl,cg,hc⟩:=markC
    have l1:l=1:=by
      fin_cases l
      · exact False.elim (different_partition_reciprocal hp old noX 0 2 (by decide) ac cg)
      · rfl
      · contradiction
    subst l
    have pref:val (v 2) K≤val (v 2) Q:=ck ▸ (hc ▸ min_le_right _ _)
    have wg:Accepts w 1 ![P,K,Q] 2:=wx ▸ (rigid_accepts_row_rename v r X 1 2).mpr cg
    have pc:val (v 0) P≤a:=rigid_sender_bank_le_maximum w (fun i=>hp (r i)) wm P K Q (reorder Y r) old' (miss' 0) wr wg
    have ka:a≤val (v 0) K:=f ▸ min_le_right _ _
    have high:a<val (v 0) K:=lt_of_le_of_ne ka (by intro e;exact pk (gen 0 ((le_antisymm pc ap).trans e)))
    have cap:=stationary_pair_head_cap v hp old.swap 0 mA (by
      intro g hg eq;apply pS;change S.erase g=P at eq;rw [←eq];exact erase_subset _ _)
    have ag:Accepts v 0 Y 2:=fun j g hg=>(cap j g hg).trans high.le
    have ry:RigidOn v 2 Y:=by
      intro j ne cg
      apply different_partition_three_flexible hp old.swap noY
      intro i;fin_cases i
      · exact ⟨2,by decide,ag⟩
      · exact ⟨0,by decide,bGrant⟩
      · exact ⟨j,ne,cg⟩
    exact (stationary_exact_middle_physical v hp ma mC P Q K S T old miss pS ap high ck pref rig ry cg).elim

theorem stationary_straight_swap_outsiders (v : Price) (hp : Positive v)
    (P Q K : Finset G) (old : Full (![P,Q,K] : Bills))
    (t k : G) (tQ : t ∈ Q) (kK : k ∈ K)
    (nQ : (Q.erase t).Nonempty) (nK : (K.erase k).Nonempty)
    {a h : ℝ} (pmax : MaxPhysicalHead (v 0) P a)
    (qmax : MaxPhysicalHead (v 1) Q h)
    (short : val (v 0) K + val (v 0) Q < 2*a)
    (otherHead : a < val (v 0) (Q.erase t))
    (rigidWhole : val (v 1) P ≤ h)
    (cheaper : v 1 k ≤ v 1 t)
    (paidFee : h < val (v 1) (K.erase k)+v 1 t) :
    let U := insert k (Q.erase t)
    let V := insert t (K.erase k)
    let Z : Bills := ![U,V,P]
    Full Z ∧ Accepts v 0 Z 0 ∧ Accepts v 1 Z 1 ∧ ¬ K ⊆ U ∧ ¬ K ⊆ V := by
  let U := insert k (Q.erase t)
  let V := insert t (K.erase k)
  let Z : Bills := ![U,V,P]
  change Full Z ∧ Accepts v 0 Z 0 ∧ Accepts v 1 Z 1 ∧ ¬ K ⊆ U ∧ ¬ K ⊆ V
  have qk : Disjoint Q K := full_disjoint ![P,Q,K] old (by decide : (1 : Agent) ≠ 2)
  have c := physical_single_swap_cross Q K qk t k tQ kK nQ nK
  have bp := bank_pool_old_complement P Q K old
  have front : Full (![P,U,V] : Bills) := full_from_bank_pool c.separate (c.full.trans bp)
  let r : Equiv.Perm Agent := Equiv.ofBijective ![1,2,0] (by decide)
  have re : reorder (![P,U,V] : Bills) r = Z := by
    funext i
    fin_cases i <;> rfl
  have zf : Full Z := re ▸ full_reorder _ front r
  have kQ : k ∉ Q := fun mem => disjoint_left.mp qk mem kK
  have tK : t ∉ K := fun mem => disjoint_left.mp qk tQ mem
  have eqU : val (v 0) U = val (v 0) (Q.erase t)+v 0 k :=
    by simpa only [add_comm] using
      val_insert (v 0) k (Q.erase t) (fun m => kQ (mem_of_mem_erase m))
  have eqV : val (v 1) V = val (v 1) (K.erase k)+v 1 t :=
    by simpa only [add_comm] using
      val_insert (v 1) t (K.erase k) (fun m => tK (mem_of_mem_erase m))
  have hA : a < val (v 0) U := by linarith [hp 0 k]
  have total : val (v 0) U + val (v 0) V = val (v 0) Q + val (v 0) K := by
    have sep : Disjoint U V := c.separate
    have same : U ∪ V = Q ∪ K := c.full
    unfold val
    rw [← Finset.sum_union sep, same, Finset.sum_union qk]
  have vA : val (v 0) V < a := by linarith only [hA,total,short]
  have hB : h < val (v 1) V := eqV.symm ▸ paidFee
  obtain ⟨q,qQ,qeq⟩ := qmax.1
  have oldQ : TwoRow.Pays (v 1) (Q.erase q) Q := by
    intro g gq
    change val (v 1) (Q.erase g) ≤ val (v 1) (Q.erase q)
    exact (qmax.2 g gq).trans_eq qeq.symm
  have newU : TwoRow.Pays (v 1) (Q.erase q) U :=
    cheaper_replace_preserves_heads (v 1) Q (Q.erase q) t k tQ kQ cheaper oldQ
  have ca : Accepts v 0 Z 0 := by
    intro j g hg
    fin_cases j
    · exact val_erase_le _ (fun x => (hp 0 x).le) g U hg
    · exact (val_erase_le _ (fun x => (hp 0 x).le) g V hg).trans (vA.trans hA).le
    · exact (pmax.2 g hg).trans hA.le
  have cb : Accepts v 1 Z 1 := by
    intro j g hg
    fin_cases j
    · exact (newU g hg).trans (qeq.trans_le hB.le)
    · exact val_erase_le _ (fun x => (hp 1 x).le) g V hg
    · exact (val_erase_le _ (fun x => (hp 1 x).le) g P hg).trans (rigidWhole.trans hB.le)
  refine ⟨zf,ca,cb,?_,?_⟩
  · obtain ⟨x,xm⟩ := nK
    have xv : x∈V := mem_insert_of_mem xm
    exact fun hs => disjoint_left.mp c.separate (hs (mem_of_mem_erase xm)) xv
  · exact fun hs => disjoint_left.mp c.separate (mem_insert_self _ _) (hs kK)

theorem stationary_straight_swap_impossible (v : Price) {b : Agent → ℝ}
    (P Q K : Finset G) (Y : Bills) (c : QuotePair v b ![P,Q,K] Y)
    (yK : Y 2=K) (pK : P≠K)
    (t k : G) (tQ : t ∈ Q) (kK : k ∈ K)
    (nQ : (Q.erase t).Nonempty) (nK : (K.erase k).Nonempty)
    {a h : ℝ} (pmax : MaxPhysicalHead (v 0) P a)
    (qmax : MaxPhysicalHead (v 1) Q h)
    (short : val (v 0) K + val (v 0) Q < 2*a)
    (otherHead : a < val (v 0) (Q.erase t))
    (rigidWhole : val (v 1) P ≤ h)
    (cheaper : v 1 k ≤ v 1 t)
    (paidFee : h < val (v 1) (K.erase k)+v 1 t)
    (floor : b 2 ≤ val (v 2) P)
    (oldOnlyWhenExact : val (v 2) P=b 2 → ∀ i,
      (b 2<val (v 2) ((![P,Q,K] : Bills) i) → (![P,Q,K] : Bills) i=K) ∧
      (b 2<val (v 2) (Y i) → Y i=K)) : False := by
  let U := insert k (Q.erase t)
  let V := insert t (K.erase k)
  let Z : Bills := ![U,V,P]
  obtain ⟨zf,za,zb,noU,noV⟩ :
      Full Z ∧ Accepts v 0 Z 0 ∧ Accepts v 1 Z 1 ∧ ¬ K ⊆ U ∧ ¬ K ⊆ V :=
    stationary_straight_swap_outsiders v c.pos P Q K c.fullX t k tQ kK nQ nK
      pmax qmax short otherHead rigidWhole cheaper paidFee
  have out : ∀ j≠2, Accepts v j Z j := by
    intro j hj
    fin_cases j
    · exact za
    · exact zb
    · exact False.elim (hj rfl)
  have ze : EFX v Z := by
    rcases lt_or_eq_of_le floor with hi|same
    · exact strict_receipt v c.pos 2 (c.max 2) Z zf out hi
    · let L := fun F : Finset G => ∃ i, F=(![P,Q,K] : Bills) i ∨ F=Y i
      have listed : OnlyReceipts v L := by
        intro W wf we i
        rcases c.exclusive W wf we with bx|by'
        · exact ⟨i,Or.inl (congrFun bx i)⟩
        · exact ⟨i,Or.inr (congrFun by' i)⟩
      have excl : ∀ j≠2, ∀ F : Finset G, F ⊆ Z j → L F → val (v 2) F ≤ b 2 := by
        intro j j2 F fj lf
        by_contra! expensive
        have fk : F=K := by
          obtain ⟨i,xi|yi⟩ := lf
          · exact xi.trans ((oldOnlyWhenExact same.symm i).1 (xi ▸ expensive))
          · exact yi.trans ((oldOnlyWhenExact same.symm i).2 (yi ▸ expensive))
        fin_cases j
        · exact noU (fk ▸ fj)
        · exact noV (fk ▸ fj)
        · exact j2 rfl
      exact stable_receipt v c.pos 2 (c.max 2) Z zf out floor L listed excl
  rcases c.exclusive Z zf ze with hx|hy
  · exact pK (congrFun hx 2)
  · exact pK ((congrFun hy 2).trans yK)

theorem stationary_straight_reverse_head (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y)
    (bHigh : b 1 < val (v 1) (X 1)) (rare : Y 1 ≠ X 1)
    (cGrant : Accepts v 2 X 0) (p : G) (pP : p ∈ X 0)
    (nU : ((X 0).erase p).Nonempty)
    {f : ℝ} (qmax : MaxPhysicalHead (v 0) (X 1) f) :
    val (v 0) ((X 0).erase p) < f := by
  by_contra! aBig
  let U := (X 0).erase p
  let V := insert p (X 2)
  let Z : Bills := ![U,X 1,V]
  have oldCut := full_named_cut X c.fullX (1:Agent) 0 2 (by decide) (by decide) (by decide)
  have newCut : FloorTrim.Cut univ (X 1) V U := shift_atom_across_cut oldCut pP
  have nX := nonempty_receipts v c.pos X c.fullX c.fairX
  have bOther : ∀ g∈X 1, val (v 2) ((X 1).erase g) ≤
      min (val (v 2) (X 0)) (val (v 2) (X 2)) :=
    fun g gg => le_min (cGrant 1 g gg) (c.fairX 2 1 g gg)
  by_cases small : val (v 0) V < f
  · have zRows : namedCut 1 2 0 (X 1) V U = Z := by
      funext j
      fin_cases j <;> rfl
    have zf : Full Z := zRows ▸ namedCut_full 1 2 0 (by decide) (by decide) (by decide)
      (X 1) V U newCut
    have va : f ≤ val (v 0) U := aBig
    have grow : val (v 2) (X 2) ≤ val (v 2) V :=
      val_mono _ (fun g => (c.pos 2 g).le) (subset_insert p (X 2))
    have payA : Accepts v 0 Z 0 := by
      intro j g hg
      fin_cases j
      · exact val_erase_le _ (fun x => (c.pos 0 x).le) g U hg
      · exact (qmax.2 g hg).trans va
      · exact (val_erase_le _ (fun x => (c.pos 0 x).le) g V hg).trans (small.le.trans va)
    have payC : Accepts v 2 Z 2 := by
      intro j g hg
      fin_cases j
      · exact ((head_mono (v 2) (fun x => (c.pos 2 x).le) (erase_subset p (X 0)) g).trans
          (c.fairX 2 0 g (mem_of_mem_erase hg))).trans grow
      · exact (c.fairX 2 1 g hg).trans grow
      · exact val_erase_le _ (fun x => (c.pos 2 x).le) g V hg
    have pay : ∀ j≠1, Accepts v j Z j := by
      intro j hj
      fin_cases j
      · exact payA
      · exact False.elim (hj rfl)
      · exact payC
    have zFair : EFX v Z := strict_receipt v c.pos 1 (c.max 1) Z zf pay bHigh
    rcases c.exclusive Z zf zFair with hx|hy
    · have imp : p∈U := by
        change p∈Z 0
        rw [hx]
        exact pP
      exact (mem_erase.mp imp).1 rfl
    · exact rare (congrFun hy 1).symm
  · exact strict_bank_double_floor v c 1 0 2 (by decide) (by decide) (by decide)
      (X 1) V U (X 0) (X 2) bHigh newCut oldCut
      (insert_nonempty _ _) nU (nX 0) (nX 2)
      (fun g gg => le_min ((qmax.2 g gg).trans (le_of_not_gt small)) ((qmax.2 g gg).trans aBig))
      bOther (Or.inr rare)

theorem stationary_fresh_straight_cash (v : Price) (hp : Positive v)
    {b c : ℝ} (ma : MaximalPotential v b) (mc : RowPotential v 1 c)
    (P K Q : Finset G) (Y : Bills)
    (old : ExhaustivePair v (![P,K,Q] : Bills) Y)
    (miss : ∀ i,Y i≠P) (cost : b≤val (v 0) P)
    (cheap : val (v 0) K<b) (high : c<val (v 1) P)
    (rig : RigidOn v 2 ![P,K,Q]) {a : ℝ}
    (aph : MaxPhysicalHead (v 0) P a) :
    val (v 0) (K∪Q)<2*a ∧ ¬Accepts v 1 ![P,K,Q] 2 := by
  have pNE := nonempty_receipts v hp _ old.fullX old.fairX 0
  obtain ⟨hB,hbm⟩:=max_physical_head_exists (v 2) P pNE
  obtain ⟨hC,hcm⟩:=max_physical_head_exists (v 1) P pNE
  obtain ⟨raw,_,nQ⟩:=rigid_path_no_triangle v hp ma P K Q Y old miss cost cheap rig hbm hcm
  obtain ⟨U,hU,un,vn,bd,be⟩:=raw
  let r:=@senderRotation
  let w:=rowPrice r v
  have rc:RowPotential w 0 c:=(row_potential_reprice v r 0 c).mpr mc
  have m:MaximalPotential w c:=by
    have id : rowPrice (Equiv.refl Agent) w=w:=rfl
    simpa [RowPotential, id] using rc
  have xx:reorder (![P,K,Q] : Bills) r=![K,Q,P]:=by
    funext j;fin_cases j <;> rfl
  have old':ExhaustivePair w (![K,Q,P] : Bills) (reorder Y r):=xx ▸ old.relabel r
  have kp:K≠P:=(receipt_injective v hp _ old.fullX old.fairX).ne (by decide : (1:Agent)≠0)
  have noY:(reorder Y r) 0≠P:=miss 1
  have small:=fresh_raw_cut_forces_chooser_budget w (fun i=>hp (r i)) m old' P kp noY high U hU un vn hbm.2 aph.2 bd be
  have pool:=bank_pool_old_complement P K Q old.fullX
  exact ⟨pool.symm ▸ small,nQ⟩

theorem stationary_exact_marked_crossed (v : Price) (d:Agent→ℝ)
    (P Q K S T : Finset G) (c: QuotePair v d (![P,Q,K] : Bills) ![S,T,K])
    (markA : AttainsQuote v 0 ![P,Q,K] (d 0)) (markC : AttainsQuote v 2 ![P,Q,K] (d 2))
    (markB : AttainsQuote v 1 ![S,T,K] (d 1)) (ck: val (v 2) K=d 2)
    (miss : ∀ i, (![S,T,K] : Bills) i≠P) (pS : ¬P⊆S) (tQ : ¬T⊆Q) : False := by
  let X:Bills:=![P,Q,K]
  let Y:Bills:=![S,T,K]
  have old: ExhaustivePair v X Y:=⟨c.fullX,c.fairX,c.fullY,c.fairY,fun e=>miss 0 (congrFun e 0).symm,c.exclusive⟩
  obtain ⟨rig,ap,cheap,highCP,highBQ,cGrant⟩:=stationary_exact_front v c.pos c.gen P Q K S T old (c.max 0) (c.max 1) (c.max 2) markA markC markB ck miss pS tQ
  have pk:P≠K:=(receipt_injective v c.pos X c.fullX c.fairX).ne (by decide:(0:Agent)≠2)
  have rare:T≠Q:=fun e=>tQ (e ▸ Subset.rfl)
  let r:=flip12
  let w:=rowPrice r v
  have wx:reorder X r=(![P,K,Q] : Bills):=by funext i;fin_cases i <;> rfl
  have old':ExhaustivePair w ![P,K,Q] (reorder Y r):=wx ▸ old.relabel r
  have wm:MaximalPotential w (d 0):=maximum_swap_outsiders v ((row_zero_is_maximal v _).mp (c.max 0))
  have wc:RowPotential w 1 (d 2):=(row_potential_reprice v r 1 (d 2)).mpr (c.max 2)
  have wr:RigidOn w 2 ![P,K,Q]:=wx ▸ (rigid_rotate_iff v r X 2).mpr rig
  have miss' : ∀j,(reorder Y r) j≠P:=fun j=>miss (r j)
  have n:=nonempty_receipts v c.pos X c.fullX c.fairX
  obtain ⟨a,am⟩:=max_physical_head_exists (v 0) P (n 0)
  obtain ⟨p,pP,pe⟩:=am.1
  obtain ⟨f,fm⟩:=max_physical_head_exists (v 0) Q (n 1)
  obtain ⟨t,tQ',te⟩:=fm.1
  obtain ⟨h,hm⟩:=max_physical_head_exists (v 1) Q (n 1)
  obtain ⟨q,qQ,qe⟩:=hm.1
  obtain ⟨u,um⟩:=max_physical_head_exists (v 1) K (n 2)
  obtain ⟨z,zK,ze⟩:=um.1
  have short0:= (stationary_fresh_straight_cash w (fun i=>c.pos (r i)) wm wc P K Q (reorder Y r)
    old' miss' ap cheap highCP wr am).1
  have dk:Disjoint K Q:=full_disjoint X old.fullX (i:=2) (j:=1) (by decide)
  have duo:val (v 0) (K∪Q)=val (v 0) K+val (v 0) Q:=sum_union dk
  change val (v 0) (K∪Q)<2*a at short0
  rw [duo] at short0
  have hak:=val_nonneg (v 0) (fun g=>(c.pos 0 g).le) K
  have haq:=val_nonneg (v 0) (fun g=>(c.pos 0 g).le) Q
  have valueNe (s:Finset G) (i:Agent) (gt:0<val (v i) s) : s.Nonempty:=by
    by_contra e
    simp [not_nonempty_iff_eq_empty.mp e,val_empty] at gt
  have pn:(P.erase p).Nonempty:=valueNe _ 0 (by linarith)
  have rev:=stationary_straight_reverse_head v c highBQ rare cGrant p pP pn fm
  change val (v 0) (P.erase p)<f at rev
  have rh:a<val (v 0) (Q.erase t):=by linarith
  have hK:val (v 1) K<h:=rigid_max_head_above_others v c.pos X 1 rig hm 2 (by decide)
  have hP:val (v 1) P<h:=rigid_max_head_above_others v c.pos X 1 rig hm 0 (by decide)
  have qm:MaxPhysicalHead (v 1) Q (val (v 1) (Q.erase q)):=qe.symm ▸ hm
  have fee := crossed_rigid_fee_from_donation w (fun i=>c.pos (r i)) wm P K Q (reorder Y r) old' miss' ap cheap wr q qQ qm um
  change val (v 1) (Q.erase q)<u+v 1 q at fee
  have qmin:=min_atom_of_max_head (v 1) Q q qQ qm
  have qLt:=qmin t tQ'
  have valK:=val_erase (v 1) z K zK
  have cheaper:v 1 z≤v 1 t:=by linarith
  have paid:h<val (v 1) (K.erase z)+v 1 t:=by linarith
  have qn:(Q.erase q).Nonempty:=valueNe _ 1 (by linarith [val_nonneg (v 1) (fun g=>(c.pos 1 g).le) K])
  have tn:(Q.erase t).Nonempty:=(erase_nonempty tQ').mpr ((erase_nonempty qQ).mp qn)
  obtain ⟨l,lm⟩:=qn
  have lm' :l∈Q:=mem_of_mem_erase lm
  have vl:=val_erase (v 1) l (Q.erase q) lm
  have lnn:=val_nonneg (v 1) (fun g=>(c.pos 1 g).le) ((Q.erase q).erase l)
  have qCheap:=qmin l lm'
  have zn:(K.erase z).Nonempty:=valueNe _ 1 (by linarith)
  exact stationary_straight_swap_impossible v P Q K Y c rfl pk t z tQ' zK tn zn am hm short0 rh hP.le cheaper paid highCP.le (fun eq=>(ne_of_lt highCP eq.symm).elim)
end AllocationTheory.AllInventory
