import MinimumMultiplicity.Singletons.TrueMarks
import MinimumMultiplicity.AllocationTheory.TwoMarkerBid
namespace AllocationTheory.Singletons
open Finset ValuationTools.FiniteRepricing
open AllocationTheory.AllInventory (Agent val reorder Accepts)
variable {n:Nat}
local notation "A" => Agent
local notation "G" => Fin (n+4)
local notation "Market" => (A→G→ℝ)
local notation "Owner" => (G→A)
theorem flip_board {v:Market} (p: Pair v) (s:Bool):p.flip.board (!s)=p.board s:=by cases s <;>rfl
def Marks.flip {v:Market} {p:Pair v} (m:Marks p) : Marks p.flip where
  floor:=m.floor
  side:=fun i=>!(m.side i)
  other:=m.other
  away:=m.away
  actual:=m.actual
  grant:=fun i=>by rw [flip_board]; exact m.grant i
  own:=fun i=>by rw [flip_board]; exact m.own i
  alt:=fun i=>by rw [flip_board]; exact m.alt i
namespace Shifted
open AllocationTheory.CrossingScalar (Pays)
private theorem canonical {v:Market} (p:Pair v) (m:Marks p) (i:A) (F P Q:Finset G)
  (fx:F≠packet p.X i) (fy:F≠packet p.Y i)
  (pf:Disjoint P F) (qf:Disjoint Q F) (pq:Disjoint P Q) (pn:P.Nonempty) (qn:Q.Nonempty)
  (a:Pays (v (Equiv.swap (0:A) i 1)) P F) (b:Pays (v (Equiv.swap (0:A) i 2)) Q F)
  (c:Pays (v (Equiv.swap (0:A) i 1)) P Q) (d:Pays (v (Equiv.swap (0:A) i 2)) Q P) :
  val (v i) F≤m.floor i := by
  let e:=Equiv.swap (0:A) i
  let u:=AllInventory.rowPrice e v
  have ei : e 0=i:=Equiv.swap_apply_left ..
  have pos : AllInventory.Positive u:=fun j g=>p.positive (e j) g
  have only:=BareSpecial.catalogue_names v _ _ p.only_packets e
  have h:=BareSpecial.partial_target_bound u pos (m.actual i) _ _ only F P Q
    (by simpa [reorder,ei] using fx) (by simpa [reorder,ei] using fy) pf qf pq pn qn a b c d
  simpa [u,AllInventory.rowPrice,ei] using h

theorem partial_cap {v:Market} (p:Pair v) (m:Marks p) {i j k:A} (ij:i≠j) (ik:i≠k) (jk:j≠k)
  (F P Q:Finset G) (fx:F≠packet p.X i) (fy:F≠packet p.Y i)
  (pf:Disjoint P F) (qf:Disjoint Q F) (pq:Disjoint P Q) (pn:P.Nonempty) (qn:Q.Nonempty)
  (a:Pays (v j) P F) (b:Pays (v k) Q F) (c:Pays (v j) P Q) (d:Pays (v k) Q P) :
  val (v i) F≤m.floor i := by
  have order : ∀ i j k:A,i≠j→i≠k→j≠k→
     (Equiv.swap (0:A) i 1=j ∧ Equiv.swap (0:A) i 2=k) ∨
     (Equiv.swap (0:A) i 1=k ∧ Equiv.swap (0:A) i 2=j) := by decide
  rcases order i j k ij ik jk with ⟨x,y⟩|⟨x,y⟩
  · exact canonical p m i F P Q fx fy pf qf pq pn qn (x ▸ a) (y ▸ b) (x ▸ c) (y ▸ d)
  · exact canonical p m i F Q P fx fy qf pf pq.symm qn pn (x ▸ b) (y ▸ a) (x ▸ d) (y ▸ c)

theorem reserve_cap {v:Market} (p:Pair v) (m:Marks p) {a b k:A} (ab:a≠b) (ak:a≠k) (bk:b≠k)
    (K:Finset G) (old:packet p.X k=K) (new:packet p.Y k=K) (h u t:G) (D:Finset G)
    (hu:h≠u) (ht:h≠t) (ut:u≠t) (nd:h∉D ∧ u∉D ∧ t∉D)
    (fa:∀g,v a g≤v a h) (fb:∀g,v b g≤v b u)
    (can:∃ S⊆D,S.Nonempty ∧ (v a h≤val (v a) S ∨ v b u≤val (v b) S)):
    min (val (v k) {h,t}) (val (v k) {u,t})≤val (v k) K := by
  have mono (i:A) : Monotone (val (v i)) :=fun _ _=>AllInventory.val_mono _ (fun g=>(p.positive i g).le)
  obtain ⟨P,Q,F,R,cap⟩:=TwoMarker.reserve_bid _ _ _ (mono a) (mono b) (mono k) h u t D hu ht ut nd
    (by simpa [AllInventory.val] using fa u) (by simpa [AllInventory.val] using fa t)
    (by simpa [AllInventory.val] using fb h) (by simpa [AllInventory.val] using fb t)
    (by simpa [AllInventory.val] using can)
  by_contra! h
  have expensive := h.trans_le cap
  have fresh:F≠K := fun eq=> (ne_of_gt expensive) (congrArg (val (v k)) eq)
  have pay:=partial_cap p m (Ne.symm ak) (Ne.symm bk) ab F P Q (old ▸ fresh) (new ▸ fresh)
    R.ac R.bc R.ab R.neA R.neB R.aC R.bC R.aB R.bA
  have top:=m.own k
  have upper:m.floor k≤val (v k) K := by
    cases z:m.side k <;> simpa [Pair.board,z,old,new] using top
  exact expensive.not_ge (pay.trans upper)

structure Config {v:Market} (p:Pair v) (a b k:A) (h u z:G) (K:Finset G) : Prop where
  ab:a≠b
  ak:a≠k
  bk:b≠k
  hu:h≠u
  hz:h≠z
  uz:u≠z
  Xa:packet p.X a={h}
  Xb:packet p.X b={z,u}
  Xk:packet p.X k=K
  Ya:packet p.Y a={z,h}
  Yb:packet p.Y b={u}
  Yk:packet p.Y k=K
namespace Config
variable {v:Agent→Fin (n+4)→ℝ} {p:@Pair n v} {a b k:Agent} {h u z:Fin (n+4)} {K:Finset (Fin (n+4))}
theorem flip (C:Config p a b k h u z K) : Config p.flip b a k u h z K :=
  ⟨Ne.symm C.ab,C.bk,C.ak,Ne.symm C.hu,C.uz,C.hz,C.Yb,C.Ya,C.Yk,C.Xb,C.Xa,C.Xk⟩
theorem favourite (C:Config p a b k h u z K) (g:G) : v a g ≤ v a h := by
  by_cases eq:g=h
  · rw [eq]
  · exact (bare_favourite p p.oldX C.Xa _ eq).le
theorem spread (C:Config p a b k h u z K) : h∉K ∧ u∉K ∧ z∉K := by
  have xa:p.X h=a := (memP ..).mp (C.Xa ▸ mem_singleton_self _)
  have xb:p.X u=b := (memP ..).mp (C.Xb ▸ Finset.mem_insert_of_mem (mem_singleton_self u))
  have xz:p.X z=b := (memP ..).mp (C.Xb ▸ mem_insert_self _ _)
  have mk {g:G} (gm:g∈K) : p.X g=k := (memP ..).mp (C.Xk ▸ gm)
  exact ⟨fun g=>C.ak (xa.symm.trans (mk g)),fun g=>C.bk (xb.symm.trans (mk g)),fun g=>C.bk (xz.symm.trans (mk g))⟩
theorem covered (C:Config p a b k h u z K) (i:A) : v i h ≤ val (v i) (packet p.X i) := by
  rcases trio a b k C.ab C.ak C.bk i with eq|eq|eq
  · rw [eq];simp [C.Xa,AllInventory.val]
  · rw [eq,C.Xb]
    exact (C.flip.favourite h).trans (Finset.single_le_sum (fun t _=>(p.positive _ t).le) (Finset.mem_insert_of_mem (mem_singleton_self u)))
  · rw [eq];have guard:=packet_efx (fun i g=>(p.positive i g).le) p.oldY k a z
      (C.Ya ▸ mem_insert_self _ _)
    rw [C.Xk]
    simpa [C.Yk,C.Ya,C.hz,Ne.symm C.hz,AllInventory.val] using guard

theorem bounds (C:Config p a b k h u z K) (m:Marks p) (no:¬Same p) :
    m.floor b≤v b u ∧ val (v b) K<v b u := by
  obtain ⟨i,t,_,own,y,rig,rich⟩:=donation_forced p no C.Xa C.covered
  have xz:p.X z=b := (memP ..).mp (C.Xb ▸ mem_insert_self _ _)
  have yz:p.Y z=a := (memP ..).mp (C.Ya ▸ mem_insert_self _ _)
  have tz:t=z := by
    by_contra diff
    rw [y] at yz;simp [send,Ne.symm diff,xz] at yz;exact C.ab yz.symm
  subst t
  have ib:=own.symm.trans xz;rw [ib] at rig rich
  have useY:=rigid_next p m b rig
  have top:=m.own b
  have big:=rich k (Ne.symm C.bk)
  exact ⟨by simpa [useY,Pair.board,C.Yb,AllInventory.val] using top,
         by simpa [C.Xb,C.Xk,C.uz,Ne.symm C.uz,AllInventory.val] using big⟩
end Config

namespace Config
variable {v:Agent→Fin (n+4)→ℝ} {p:@Pair n v} {a b k:Agent} {h u z:Fin (n+4)} {K:Finset (Fin (n+4))}

theorem head_low (C:Config p a b k h u z K) (m:Marks p) (no:¬Same p) (s:G) (sm:s∈K) :
    val (v k) (K.erase s)<v k u := by
  by_contra! hi
  have nK:K.Nonempty:=⟨s,sm⟩
  have wide:2≤K.card:= C.Xk ▸ others_wide p p.oldX (show width p.X a=1 by simp [width,C.Xa]) (Ne.symm C.ak)
  obtain ⟨t,tm,least⟩:=exists_min_image K (v k) nK
  have large:v k u≤val (v k) (K.erase t) := by
    have e1:=AllInventory.val_erase (v k) s K sm
    have e2:=AllInventory.val_erase (v k) t K tm
    linarith [least _ sm]
  have nk:(K.erase t).Nonempty := by
    apply card_pos.mp;rw [card_erase_of_mem tm];omega
  obtain ⟨g,gm⟩:=nk
  have tp:v k t≤val (v k) (K.erase t) := (least _ (mem_erase.mp gm).2).trans
      (Finset.single_le_sum (fun g _=>(p.positive k g).le) gm)
  have th:t≠h:=fun e=>C.spread.1 (e ▸ tm)
  have tu:t≠u:=fun e=>C.spread.2.1 (e ▸ tm)
  have tz:t≠z:=fun e=>C.spread.2.2 (e ▸ tm)
  let F : Finset G:={t,u}
  have freshX:F≠packet p.X b := by
    rw [C.Xb];intro eq
    exact (by have q:t∈({z,u}:Finset G):=eq ▸ (mem_insert_self t {u} : t∈F);simp [tz,tu] at q)
  have freshY:F≠packet p.Y b := by
    rw [C.Yb];intro eq;exact tu (mem_singleton.mp (eq ▸ (mem_insert_self t {u} : t∈F)))
  have outa:Pays (v a) {h} F := by
    intro g gm; rcases mem_insert.mp gm with rfl|e
    · simpa [F,tu,AllInventory.val,CrossingScalar.cash] using C.favourite u
    · obtain rfl:=mem_singleton.mp e
      simpa [F,tu,AllInventory.val,CrossingScalar.cash] using C.favourite t
  have outk:Pays (v k) (K.erase t) F := by
    intro g gm; rcases mem_insert.mp gm with rfl|e
    · simpa [F,tu,AllInventory.val,CrossingScalar.cash] using large
    · obtain rfl:=mem_singleton.mp e
      simpa [F,tu,AllInventory.val,CrossingScalar.cash] using tp
  have cross:Pays (v a) {h} (K.erase t) := by
    intro g gm
    have old:=packet_efx (fun i z=>(p.positive i z).le) p.oldX a k g (C.Xk ▸ (mem_erase.mp gm).2)
    rw [C.Xk,C.Xa] at old
    exact (AllInventory.val_mono _ (fun g=>(p.positive a g).le) (erase_subset_erase g (erase_subset t K))).trans old
  have bare:Pays (v k) (K.erase t) {h} := by
    intro g gm;obtain rfl:=mem_singleton.mp gm
    simpa [CrossingScalar.cash,AllInventory.val] using AllInventory.val_nonneg (v k) (fun g=>(p.positive k g).le) (K.erase t)
  have d1:Disjoint ({h}:Finset G) F := by simp [F,Ne.symm th,C.hu]
  have d2:Disjoint (K.erase t) F := by simp [F,C.spread.2.1]
  have d3:Disjoint ({h}:Finset G) (K.erase t) := by simp [C.spread.1]
  have cap:=partial_cap p m (Ne.symm C.ab) C.bk C.ak F {h} (K.erase t) freshX freshY
    d1 d2 d3 (singleton_nonempty _) ⟨g,gm⟩ outa outk cross bare
  have top:=(C.bounds m no).1
  have exp:v b u<val (v b) F := by simpa [F,AllInventory.val,tu] using p.positive b t
  exact exp.not_ge (cap.trans top)
end Config

namespace Config
variable {v:Agent→Fin (n+4)→ℝ} {p:@Pair n v} {a b k:Agent} {h u z:Fin (n+4)} {K:Finset (Fin (n+4))}

theorem budgets (C:Config p a b k h u z K) (m:Marks p) (no:¬Same p) (t:G) (tm:t∈insert z K) :
    val (v a) ((insert z K).erase t)≤v a h ∧ val (v b) ((insert z K).erase t)≤v b u := by
  rcases mem_insert.mp tm with eq|inK
  · subst t
    rw [erase_insert C.spread.2.2]
    exact ⟨(C.flip.bounds m.flip (flip_diff p no)).2.le,(C.bounds m no).2.le⟩
  let D:Finset G:=(insert z K).erase t
  change val (v a) D≤_ ∧ val (v b) D≤_
  by_contra fail
  have yes : v a h≤val (v a) D ∨ v b u≤val (v b) D := by
    rcases le_total (v a h) (val (v a) D) with ok|la
    · exact Or.inl ok
    · exact Or.inr (le_of_not_ge (fun lb=>fail ⟨la,lb⟩))
  have tz:t≠z:=fun e=>C.spread.2.2 (e ▸ inK)
  have th:t≠h:=fun e=>C.spread.1 (e ▸ inK)
  have tu:t≠u:=fun e=>C.spread.2.1 (e ▸ inK)
  have out:h∉D ∧ u∉D ∧ t∉D := by simp [D,C.hz,C.uz,C.spread.1,C.spread.2.1]
  have present : D.Nonempty := ⟨z,mem_erase.mpr ⟨Ne.symm tz,mem_insert_self ..⟩⟩
  have ub:=reserve_cap p m C.ab C.ak C.bk K C.Xk C.Yk h u t D C.hu (Ne.symm th) (Ne.symm tu) out
    C.favourite C.flip.favourite ⟨D,subset_rfl,present,yes⟩
  have lowH:=C.flip.head_low m.flip (flip_diff p no) t inK
  have lowU:=C.head_low m no t inK
  have rem:=AllInventory.val_erase (v k) t K inK
  have over (g:G) (ne:g≠t) (low:val (v k) (K.erase t)<v k g) : val (v k) K<val (v k) {g,t} := by
    rw [AllInventory.val_insert _ _ _ (by simpa using ne)]
    simpa [AllInventory.val,rem] using (show val (v k) K<v k g+v k t by linarith)
  exact (lt_min (over h (Ne.symm th) lowH) (over u (Ne.symm tu) lowU)).not_ge ub

theorem impossible (C:Config p a b k h u z K) (m:Marks p) (no:¬Same p) : False := by
  let W:=send p.X k z
  have zz : p.X z=b := (memP ..).mp (C.Xb ▸ mem_insert_self _ _)
  have zk : p.X z≠k := zz ▸ C.bk
  have wa : packet W a={h} := (packet_send_unmoved p.X k z (zz ▸ C.ab) C.ak).trans C.Xa
  have wb : packet W b={u} := by
    have e:=packet_send_from p.X k z zk
    rw [zz,C.Xb,erase_insert (by simpa using Ne.symm C.uz)] at e;exact e
  have wk : packet W k=insert z K := (packet_send_to p.X k z zk).trans (congrArg (insert z) C.Xk)
  have fair : AllInventory.EFX v (packet W) := by
    intro i j g gm
    rcases trio a b k C.ab C.ak C.bk j with ja|jb|jc
    · rw [ja,wa] at gm ⊢
      obtain rfl:=mem_singleton.mp gm;simpa [AllInventory.val] using AllInventory.val_nonneg (v i) (fun g=>(p.positive i g).le) (packet W i)
    · rw [jb,wb] at gm ⊢
      obtain rfl:=mem_singleton.mp gm;simpa [AllInventory.val] using AllInventory.val_nonneg (v i) (fun g=>(p.positive i g).le) (packet W i)
    · rw [jc,wk] at gm ⊢
      rcases trio a b k C.ab C.ak C.bk i with ia|ib|ic
      · rw [ia,wa];simpa [AllInventory.val] using (C.budgets m no g gm).1
      · rw [ib,wb];simpa [AllInventory.val] using (C.budgets m no g gm).2
      · rw [ic,wk];exact AllInventory.val_erase_le _ (fun g=>(p.positive k g).le) _ _ gm
  have lose : z∈packet W k := wk ▸ mem_insert_self _ _
  rcases p.only_packets _ (packet_full W) fair with X|Y
  · exact C.spread.2.2 (C.Xk ▸ (congrFun X k ▸ lose))
  · exact C.spread.2.2 (C.Yk ▸ (congrFun Y k ▸ lose))
end Config

namespace Config
variable {v:Agent→Fin (n+4)→ℝ} {p:@Pair n v} {a b k:Agent} {h u z:Fin (n+4)} {K:Finset (Fin (n+4))}
theorem distinct_partitions (C:Config p a b k h u z K) : ¬ Same p := by
  rintro ⟨r,H⟩
  have e:=H a;rw [C.Xa] at e
  rcases trio a b k C.ab C.ak C.bk (r a) with ra|rb|rk
  · rw [ra,C.Ya] at e
    exact (Ne.symm C.hz) (mem_singleton.mp (e.symm ▸ (mem_insert_self z {h})))
  · rw [rb,C.Yb] at e;exact C.hu (Finset.singleton_inj.mp e)
  · rw [rk,C.Yk] at e;exact C.spread.1 (e ▸ mem_singleton_self h)
end Config

theorem no_pair_donor {v:Market} (p:Pair v) (m:Marks p) {a b:A} (ab:a≠b) {h z:G}
    (bare:packet p.X a={h}) (zb:p.X z=b) (Y:p.Y=send p.X a z) (two:width p.X b=2) : False := by
  obtain ⟨k,ka,kb⟩:=(by decide : ∀ a b:A,∃ k:A,k≠a ∧ k≠b) a b
  have zm:z∈packet p.X b := (memP ..).mpr zb
  have size:((packet p.X b).erase z).card=1 := by rw [card_erase_of_mem zm];change width p.X b-1=1;omega
  obtain ⟨u,eu⟩:=card_eq_one.mp size
  have um:u∈(packet p.X b).erase z:=eu ▸ mem_singleton_self _
  have uz:= (mem_erase.mp um).1
  have hu:h≠u:=fun eq=>ab (((memP ..).mp (bare ▸ mem_singleton_self _)).symm.trans (eq ▸ (memP ..).mp (mem_erase.mp um).2))
  have hz:h≠z:=fun eq=>ab (((memP ..).mp (bare ▸ mem_singleton_self _)).symm.trans (eq ▸ zb))
  have za:p.X z≠a:=zb ▸ Ne.symm ab
  have oldpair:packet p.X b={z,u} := by rw [←eu,insert_erase zm]
  have ya:packet p.Y a={z,h} := by rw [Y,packet_send_to p.X a z za,bare]
  have yb:packet p.Y b={u} := by rw [Y,←zb,packet_send_from p.X a z za,zb,eu]
  have yk:packet p.Y k=packet p.X k:=Y ▸ packet_send_unmoved p.X a z (zb ▸ kb) ka
  let C:Config p a b k h u z (packet p.X k):=
    ⟨ab,Ne.symm ka,Ne.symm kb,hu,hz,uz,bare,oldpair,rfl,ya,yb,yk⟩
  exact C.impossible m C.distinct_partitions

end Shifted
end AllocationTheory.Singletons
