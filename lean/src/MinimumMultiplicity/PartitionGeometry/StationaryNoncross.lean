import MinimumMultiplicity.PartitionGeometry.PhysicalPartition
import MinimumMultiplicity.ExteriorGeometry.MixedDoor
namespace InventoryTheorem.Stationary
open Finset ValuationTools.FiniteRepricing AllocationTheory AllocationTheory.AllInventory
abbrev A := Agent
variable {k:Nat}
local notation "G" => Fin (k+3)
local notation "Board" => A→Finset G
local notation "Market" => A→G→ℝ

def NoDoubleUnique (k:Nat) : Prop :=
  ∀ (v:A→Fin (k+3)→ℝ) (b:A→ℝ) (X Y:A→Finset (Fin (k+3))),
    QuotePair v b X Y → (∀i, Y i ≠ X 1) → (∀i,Y i ≠ X 2) →
    (2≤(X 0).card) → (2≤(X 1).card) → (2≤(X 2).card) →
    FloorAlternate v 1 X (b 1) → FloorAlternate v 2 X (b 2) → False

theorem anti_aligned {v:Market} {b:A→ℝ} {K P Q D:Finset G}
    (c:QuotePair v b (![K,P∪D,Q]:Board) (![K,Q∪D,P]:Board))
    (nD:D.Nonempty) (dP:Disjoint D P) (dQ:Disjoint D Q) (pq:P≠Q) :False:=by
  obtain ⟨x,hx⟩:=nD
  have px:x∉P:=fun h=>disjoint_left.mp dP hx h
  have qx:x∉Q:=fun h=>disjoint_left.mp dQ hx h
  have guard (R:Finset G) (xx:x∉R): R⊆(R∪D).erase x:=by
    intro t ht;exact mem_erase.mpr ⟨fun e=>xx (e ▸ ht),mem_union_left _ ht⟩
  have u:=c.fairX 2 1 x (show x∈P∪D from mem_union_right _ hx)
  have w:=c.fairY 2 1 x (show x∈Q∪D from mem_union_right _ hx)
  have a:val (v 2) P ≤ val (v 2) Q:=(val_mono _ (fun g=>(c.pos 2 g).le) (guard P px)).trans u
  have b:val (v 2) Q ≤ val (v 2) P:=(val_mono _ (fun g=>(c.pos 2 g).le) (guard Q qx)).trans w
  exact pq (c.gen 2 (le_antisymm a b))

theorem one_grain (shadow:NoDoubleUnique k) {v:Market} {b:A→ℝ}
    {K P Q:Finset G} {x:G}
    (c:QuotePair v b (MixedOne.X K P Q x) (MixedOne.Y K P Q x))
    (hk:2≤K.card) (hp:2≤P.card) (hq:2≤Q.card) (px:x∉P) (qx:x∉Q)
    (kx:x∉K) :False:=by
  let X:=MixedOne.X K P Q x
  let Y:=MixedOne.Y K P Q x
  obtain ⟨p,pg⟩:=card_pos.mp ((by decide:0<2).trans_le hp)
  obtain ⟨q,qg⟩:=card_pos.mp ((by decide:0<2).trans_le hq)
  have dP:Disjoint K P:=full_disjoint Y c.fullY (i:=0) (j:=1) (by decide)
  have dQ:Disjoint K Q:=full_disjoint X c.fullX (i:=0) (j:=2) (by decide)
  have d:Disjoint (insert x P) Q:=full_disjoint X c.fullX (i:=1) (j:=2) (by decide)
  have pp:p∉Q:=fun h=>disjoint_left.mp d (mem_insert_of_mem pg) h
  have qq:q∉P:=fun h=>disjoint_left.mp d (mem_insert_of_mem h) qg
  have pk:P≠K:=fun e=>disjoint_left.mp dP (e ▸ pg) pg
  have qk:Q≠K:=fun e=>disjoint_left.mp dQ (e ▸ qg) qg
  have pq:P≠Q:=fun e=>pp (e ▸ pg)
  have xp:insert x P≠P:=fun e=>px (e ▸ mem_insert_self x P)
  have xq:insert x Q≠Q:=fun e=>qx (e ▸ mem_insert_self x Q)
  have xx:insert x P≠insert x Q:=by
    intro e
    have h:p∈insert x Q:=e ▸ mem_insert_of_mem pg
    rcases mem_insert.mp h with rfl|u
    · exact px pg
    · exact pp u
  have wideP:2≤(insert x P).card:=hp.trans (card_le_card (subset_insert x P))
  have wideQ:2≤(insert x Q).card:=hq.trans (card_le_card (subset_insert x Q))
  have noX: ¬ (FloorAlternate v 1 X (b 1) ∧ FloorAlternate v 2 X (b 2)):=by
    rintro ⟨a,b2⟩
    apply shadow v b X Y c _ _ hk wideP hq a b2
    · intro i;fin_cases i
      · exact fun (h:K=insert x P)=>kx (h.symm ▸ mem_insert_self x P)
      · exact xp.symm
      · exact xx.symm
    · intro i;fin_cases i
      · exact qk.symm
      · exact pq
      · exact xq
  have noY: ¬ (FloorAlternate v 1 Y (b 1) ∧ FloorAlternate v 2 Y (b 2)):=by
    rintro ⟨a,b2⟩
    apply shadow v b Y X c.flip _ _ hk hp wideQ a b2
    · intro i;fin_cases i
      · exact pk.symm
      · exact xp
      · exact pq.symm
    · intro i;fin_cases i
      · exact fun (h:K=insert x Q)=>kx (h.symm ▸ mem_insert_self x Q)
      · exact xx
      · exact xq.symm
  apply MixedOne.one_transfer v K P Q x qx px kx pq.symm pk qk _ _ c noX noY
  · apply MixedOne.layout_of Q K P x qx kx px ⟨q,qg⟩ ⟨p,pg⟩ hk
    exact full_named_cut X c.fullX 2 0 1 (by decide) (by decide) (by decide)
  · apply MixedOne.layout_of P K Q x px kx qx ⟨p,pg⟩ ⟨q,qg⟩ hk
    exact full_named_cut Y c.fullY 1 0 2 (by decide) (by decide) (by decide)

private theorem locate {Z:Board} (f:Full Z) (g:G):
    g∈Z 0 ∨ g∈Z 1 ∨ g∈Z 2 := by
  obtain ⟨i,h,_⟩:=f.2 g (mem_univ _)
  fin_cases i <;> tauto

theorem factor_missing {X Y:Board} (fx:Full X) (fy:Full Y)
    (same:X 0=Y 0) (miss:Disjoint (X 2) (Y 1)) :
    ∃ K P Q D:Finset G,
      X=![K,P∪D,Q] ∧ Y=![K,P,Q∪D] ∧
      Disjoint D K ∧ Disjoint D P ∧ Disjoint D Q := by
  let K:=X 0
  let P:=Y 1
  let Q:=X 2
  let D:=X 1\P
  have disX01:=disjoint_left.mp (full_disjoint X fx (i:=0) (j:=1) (by decide))
  have disX12:=disjoint_left.mp (full_disjoint X fx (i:=1) (j:=2) (by decide))
  have disX02:=disjoint_left.mp (full_disjoint X fx (i:=0) (j:=2) (by decide))
  have disY01:=disjoint_left.mp (full_disjoint Y fy (i:=0) (j:=1) (by decide))
  have disY12:=disjoint_left.mp (full_disjoint Y fy (i:=1) (j:=2) (by decide))
  have disY02:=disjoint_left.mp (full_disjoint Y fy (i:=0) (j:=2) (by decide))
  have old1 : X 1=P∪D :=by
    ext g
    rcases locate fx g with t|t|t
    · have nt:=disX01 t
      have ty:g∈Y 0:=same ▸ t
      have np:=disY01 ty
      simp [P,D,nt,np]
    · by_cases px:g∈P <;> simp [D,t,px]
    · have nt :g∉X 1:=fun h=>disX12 h t
      have np :g∉P:=disjoint_left.mp miss t
      simp [D,nt,np]
  have new2 : Y 2=Q∪D :=by
    ext g
    simp only [Q,D,P,mem_union,mem_sdiff]
    constructor
    · intro h
      rcases locate fx g with t|t|t
      · exact False.elim (disY02 (same ▸ t) h)
      · exact Or.inr ⟨t,fun p=>disY12 p h⟩
      · exact Or.inl t
    · rintro (q|⟨x,np⟩)
      · rcases locate fy g with y|y|y
        · exact False.elim (disX02 (same.symm ▸ y) q)
        · exact False.elim (disjoint_left.mp miss q y)
        · exact y
      · rcases locate fy g with y|y|y
        · exact False.elim (disX01 (same.symm ▸ y) x)
        · exact False.elim (np y)
        · exact y
  refine ⟨K,P,Q,D,?_,?_,?_,?_,?_⟩
  · funext i;fin_cases i
    · rfl
    · exact old1
    · rfl
  · funext i;fin_cases i
    · exact same.symm
    · rfl
    · exact new2
  · exact disjoint_left.mpr fun g hg hk=>disX01 hk (mem_sdiff.mp hg).1
  · exact disjoint_left.mpr fun g hg hp=>(mem_sdiff.mp hg).2 hp
  · exact disjoint_left.mpr fun g hg hq=>disX12 (mem_sdiff.mp hg).1 hq

def ManyAligned (k:Nat):Prop:=
  ∀ (v:A→Fin (k+3)→ℝ) (K P Q D:Finset (Fin (k+3))), AllInventory.Positive v →
  Disjoint D P → Disjoint D Q → 2≤D.card →
  ExhaustivePair v ![K,P∪D,Q] ![K,P,Q∪D] → False

theorem aligned (shadow:NoDoubleUnique k) (many:ManyAligned k)
    {v:Market} {b:A→ℝ} {X Y:Board} (c:QuotePair v b X Y)
    (ne:X≠Y) (wx:∀ i,2≤(X i).card) (wy:∀ i,2≤(Y i).card)
    (same:X 0=Y 0) (miss:Disjoint (X 2) (Y 1)):False:=by
  obtain ⟨K,P,Q,D,rfl,rfl,dK,dP,dQ⟩:=factor_missing c.fullX c.fullY same miss
  by_cases big:2≤D.card
  · exact many v K P Q D c.pos dP dQ big
      ⟨c.fullX,c.fairX,c.fullY,c.fairY,ne,c.exclusive⟩
  have non:D.Nonempty:=by
    by_contra empty
    obtain rfl:=not_nonempty_iff_eq_empty.mp empty
    exact ne (by simp)
  have card: D.card=1:=by have:=card_pos.mpr non;omega
  obtain ⟨x,rfl⟩:=card_eq_one.mp card
  have sameX:(![K,P∪{x},Q]:Board)=MixedOne.X K P Q x:=by
    simp [MixedOne.X,union_singleton]
  have sameY:(![K,P,Q∪{x}]:Board)=MixedOne.Y K P Q x:=by
    simp [MixedOne.Y,union_singleton]
  apply one_grain shadow (sameX ▸ sameY ▸ c) (wx 0) (wy 1) (wx 2)
      (disjoint_left.mp dP (mem_singleton_self x))
      (disjoint_left.mp dQ (mem_singleton_self x))
      (disjoint_left.mp dK (mem_singleton_self x))

private abbrev switch : Equiv.Perm A:=Equiv.swap 1 2
private theorem s0:switch 0=0:=by decide
private theorem s1:switch 1=2:=by decide
private theorem s2:switch 2=1:=by decide

theorem opposed {v:Market} {b:A→ℝ} {X Y:Board} (c:QuotePair v b X Y)
    (ne:X≠Y) (wx:∀i,2≤(X i).card)
    (same:X 0=Y 0) (miss:Disjoint (X 2) (Y 2)):False:=by
  let W:=reorder Y switch
  have stay:X 0=W 0:=by simpa only [W,reorder,s0] using same
  have away:Disjoint (X 2) (W 1):=by simpa only [W,reorder,s1] using miss
  obtain ⟨K,P,Q,D,xx,ww,dk,dp,dq⟩:=factor_missing c.fullX (full_reorder Y c.fullY switch) stay away
  have yy:Y=(![K,Q∪D,P]:Board):=by
    funext i
    fin_cases i
    · change Y 0=K
      have h: W 0=K:=congrFun ww 0
      simpa only [W,reorder,s0] using h
    · change Y 1=Q∪D
      have h: W 2=Q∪D:=congrFun ww 2
      simpa only [W,reorder,s2] using h
    · change Y 2=P
      have h: W 1=P:=congrFun ww 1
      simpa only [W,reorder,s1] using h
  by_cases hd:D.Nonempty
  · have d:Disjoint P Q:=by
      have dj:=full_disjoint X c.fullX (i:=1) (j:=2) (by decide)
      rw [xx] at dj
      exact dj.mono_left (subset_union_left (s₁:=P) (s₂:=D))
    have n:Q.Nonempty:=by have h:=wx 2;rw [xx] at h;exact card_pos.mp ((by decide:0<2).trans_le h)
    have pq:P≠Q:=by
      intro eq;obtain ⟨z,zq⟩:=n;exact disjoint_left.mp d (eq.symm ▸ zq) zq
    exact anti_aligned (xx ▸ yy ▸ c) hd dp dq pq
  · have de:D=∅:=not_nonempty_iff_eq_empty.mp hd
    subst D
    simp only [union_empty] at xx yy
    apply InventoryTheorem.Partition.quote_partition_exits c ne switch (wide:=wx)
    intro i;rw [xx,yy]; fin_cases i <;> rfl

theorem noncross_exit (shadow:NoDoubleUnique k) (many:ManyAligned k)
    {v:Market} {b:A→ℝ} {X Y:Board} (c:QuotePair v b X Y) (ne:X≠Y)
    (wx:∀i,2≤(X i).card) (wy:∀i,2≤(Y i).card)
    (a i j:A) (stay:X a=Y a) (ia:i≠a) (ja:j≠a) (miss:Disjoint (X i) (Y j)) :False:=by
  obtain ⟨r,r0,r2⟩:∃r:Equiv.Perm A,r 0=a ∧ r 2=i:=by
    have n:∀x y:A,y≠x→∃f:A→A,Function.Bijective f ∧ f 0=x ∧ f 2=y:=by decide
    obtain ⟨f,bij,e0,e2⟩:=n a i ia
    exact ⟨Equiv.ofBijective f bij,e0,e2⟩
  let U:=reorder X r
  let V:=reorder Y r
  have newc:=c.labelling r
  have same:U 0=V 0:=by simpa only [U,V,reorder,r0] using stay
  have diff:U≠V:=by
    intro e;apply ne;funext x
    have eq:=congrFun e (r.symm x)
    simpa only [U,V,reorder,r.apply_symm_apply] using eq
  have col:r.symm j=1 ∨ r.symm j=2:=by
    have h:r.symm j≠0:=by intro e;apply ja;rw [←r0,←e,r.apply_symm_apply]
    exact (by decide : ∀ t:A,t≠0→t=1 ∨ t=2) _ h
  have pay:Disjoint (U 2) (V (r.symm j)):=by simpa only [U,V,reorder,r.apply_symm_apply,r2] using miss
  rcases col with j1|j2
  · exact aligned shadow many newc diff (fun t=>wx (r t)) (fun t=>wy (r t)) same (j1 ▸ pay)
  · exact opposed newc diff (fun t=>wx (r t)) same (j2 ▸ pay)
end InventoryTheorem.Stationary
