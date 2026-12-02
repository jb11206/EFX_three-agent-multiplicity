import MinimumMultiplicity.AllocationTheory.MovingOldBounds
import MinimumMultiplicity.AllocationTheory.ExactCoseats
import MinimumMultiplicity.AllocationTheory.DividerTicket

namespace AllocationTheory.AllInventory

open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

def RigidOn (v : Price) (i : Agent) (X : Bills) : Prop :=
  ∀ j, j ≠ i → ¬ Accepts v i X j

def MaxPhysicalHead (w : G → ℝ) (P : Finset G) (a : ℝ) : Prop :=
  (∃ g ∈ P, val w (P.erase g) = a) ∧ ∀ g ∈ P, val w (P.erase g) ≤ a

theorem max_physical_head_exists (w : G → ℝ) (P : Finset G) (ne : P.Nonempty) :
    ∃ a, MaxPhysicalHead w P a := by
  obtain ⟨g,gg,wg⟩ := exists_max_image P (fun z => val w (P.erase z)) ne
  exact ⟨_,⟨g,gg,rfl⟩,wg⟩

theorem max_physical_head_le_whole (w : G → ℝ) (nn : ∀ g, 0 ≤ w g)
    {P : Finset G} {a : ℝ} (m : MaxPhysicalHead w P a) : a ≤ val w P := by
  obtain ⟨g,hg,rfl⟩ := m.1
  exact val_erase_le w nn g P hg

theorem rigid_max_head_above_others (v : Price) (hp : Positive v)
    (X : Bills) (i : Agent) (rigid : RigidOn v i X)
    {h : ℝ} (max : MaxPhysicalHead (v i) (X i) h) :
    ∀ j, j ≠ i → val (v i) (X j) < h := by
  intro j j0
  by_contra! afford
  have jm : j ∈ (univ.erase i : Finset Agent) := mem_erase.mpr ⟨j0,mem_univ _⟩
  obtain ⟨m,mm,cost⟩ := exists_max_image (univ.erase i : Finset Agent)
    (fun z => val (v i) (X z)) ⟨j,jm⟩
  apply rigid m (mem_erase.mp mm).1
  intro r g hg
  by_cases ri : r = i
  · subst r
    exact (max.2 g hg).trans (afford.trans (cost j jm))
  · exact (val_erase_le (v i) (fun x => (hp i x).le) g (X r) hg).trans
      (cost r (mem_erase.mpr ⟨ri,mem_univ _⟩))

theorem nonaccepted_below_accepted_pair (v : Price) (X : Bills)
    (i j m : Agent) (self : Accepts v i X i) (alt : Accepts v i X j)
    (no : ¬Accepts v i X m) :
    val (v i) (X m) < min (val (v i) (X i)) (val (v i) (X j)) := by
  by_contra! afford
  exact no (fun r g hg => (le_min (self r g hg) (alt r g hg)).trans afford)

theorem bank_pool_old_complement (K P Q : Finset G)
    (old : Full (![K,P,Q] : Bills)) : P ∪ Q = bankPool K := by
  have kp := full_disjoint ![K,P,Q] old (i:=0) (j:=1) (by decide)
  have kq := full_disjoint ![K,P,Q] old (i:=0) (j:=2) (by decide)
  ext z
  constructor
  · intro hm
    exact mem_sdiff.mpr ⟨mem_univ _,fun zk =>
      (mem_union.mp hm).elim (disjoint_left.mp kp zk) (disjoint_left.mp kq zk)⟩
  · intro hz
    obtain ⟨i,hi,_⟩ := old.2 z (mem_univ _)
    fin_cases i
    · exact False.elim ((mem_sdiff.mp hz).2 hi)
    · exact mem_union_left _ hi
    · exact mem_union_right _ hi

theorem full_from_bank_pool {K U V : Finset G} (d : Disjoint U V)
    (eq : U ∪ V = bankPool K) : Full (![K,U,V] : Bills) := by
  have ku : Disjoint K U := disjoint_left.mpr fun g hk hu =>
    (mem_sdiff.mp (eq ▸ mem_union_left V hu)).2 hk
  have kv : Disjoint K V := disjoint_left.mpr fun g hk hv =>
    (mem_sdiff.mp (eq ▸ mem_union_right U hv)).2 hk
  refine full_three K U V ku kv d ?_
  intro g
  by_cases hk : g ∈ K
  · exact Or.inl hk
  · exact Or.inr (mem_union.mp (eq.symm ▸ (mem_sdiff.mpr ⟨mem_univ _,hk⟩ :
      g ∈ bankPool K)))

theorem scalar_cut_excludes_rigid_whole (w : G → ℝ) (nn : ∀ g, 0 ≤ w g)
    (P Q U V : Finset G) (g : G) (gq : g ∈ Q)
    (hi : val w P < val w (Q.erase g))
    (pool : U ∪ V = P ∪ Q) (dis : Disjoint U V)
    (uv : TwoRow.Pays w U V) (vu : TwoRow.Pays w V U) :
    ¬ Q ⊆ U ∧ ¬ Q ⊆ V := by
  have core (D E : Finset G) (eq : D ∪ E = P ∪ Q)
      (di : Disjoint D E) (pa : TwoRow.Pays w D E) : ¬ Q ⊆ E := by
    intro ht
    have dP : D ⊆ P := by
      intro x xd
      have u : x ∈ P ∪ Q := eq ▸ mem_union_left _ xd
      exact (mem_union.mp u).resolve_right (fun xq => disjoint_left.mp di xd (ht xq))
    have fee := (head_mono w nn ht g).trans (pa g (ht gq))
    exact (not_lt_of_ge (fee.trans (val_mono w nn dP))) hi
  exact ⟨core V U ((union_comm V U).trans pool) dis.symm vu,core U V pool dis uv⟩

theorem unique_rigid_leaf_forbids_raw (
    v : Price) (hp : Positive v) {b : ℝ} (mx : MaximalPotential v b)
    (K P Q : Finset G) (Y : Bills)
    (old : ExhaustivePair v (![K,P,Q] : Bills) Y) (miss : ∀ i, Y i ≠ K)
    (atLeast : b ≤ val (v 0) K) (cheap : val (v 0) P < b)
    (rigid : RigidOn v 2 ![K,P,Q]) (D : Finset G)
    (ds : D ⊆ bankPool K) (dn : D.Nonempty) (dr : (bankPool K \ D).Nonempty)
    {hC hB : ℝ}
    (cHead : ∀ g ∈ K, val (v 2) (K.erase g) ≤ hC)
    (bHead : ∀ g ∈ K, val (v 1) (K.erase g) ≤ hB)
    (pD : hC ≤ val (v 2) D) (pE : hC ≤ val (v 2) (bankPool K \ D))
    (chooser : ∀ U ⊆ bankPool K,
      hB ≤ max (val (v 1) U) (val (v 1) (bankPool K \ U))) : False := by
  let S := bankPool K
  have nC : ∀ g, 0 ≤ v 2 g := fun g => (hp 2 g).le
  have nB : ∀ g, 0 ≤ v 1 g := fun g => (hp 1 g).le
  have pp := bank_pool_old_complement K P Q old.fullX
  have nq : Q.Nonempty := nonempty_receipts v hp _ old.fullX old.fairX 2
  obtain ⟨H,ma⟩ := max_physical_head_exists (v 2) Q nq
  obtain ⟨g,gq,ge⟩ := ma.1
  have ch : val (v 2) P < val (v 2) (Q.erase g) := ge ▸
    rigid_max_head_above_others v hp ![K,P,Q] 2 rigid ma 1 (by decide)
  obtain ⟨U,us,un,ur,cu,cv,uv,vu⟩ := TwoRow.balance (v 2) nC S D ds dn dr
  let V := S \ U
  have cU : hC ≤ val (v 2) U := (le_min pD pE).trans cu
  have cV : hC ≤ val (v 2) V := (le_min pD pE).trans cv
  have dc : Disjoint U V := disjoint_left.mpr fun x xu xv => (mem_sdiff.mp xv).2 xu
  have join : U ∪ V = S := union_sdiff_of_subset us
  have ⟨nU,nV⟩ := scalar_cut_excludes_rigid_whole (v 2) nC P Q U V g gq ch
    (join.trans pp.symm) dc uv vu
  have norep := old.no_repeat_zero (Ne.symm (miss 0))
  have cat := unique_bank_coseats v K P Q Y miss old.exhaust
  have finish (T W : Finset G) (tw : Disjoint T W) (ts : T ∪ W = S)
      (aT : ¬Q ⊆ T) (aW : ¬Q ⊆ W) (cb : hB ≤ val (v 1) T)
      (cc : hC ≤ val (v 2) W) (pref : val (v 1) W ≤ val (v 1) T)
      (guard : TwoRow.Pays (v 2) W T) : False := by
    have ful := full_from_bank_pool tw ts
    have kout (T : Finset G) (td : Disjoint T K)
        (noQ : ¬Q ⊆ T) (J : Finset G) (listed : BankListed K {(P,Q)} J)
        (hi : b < val (v 0) J) : ¬ J ⊆ T := by
      rcases listed with rfl | ⟨Z,hZ,e⟩
      · obtain ⟨y,hy⟩ := nonempty_receipts v hp _ old.fullX old.fairX 0
        exact fun sub => disjoint_left.mp td (sub hy) hy
      · have : Z = (P,Q) := mem_singleton.mp hZ
        subst Z
        rcases e with rfl | rfl
        · exact False.elim ((not_lt_of_ge cheap.le) hi)
        · exact noQ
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
    have tK := full_disjoint ![K,T,W] ful (i:=1) (j:=0) (by decide)
    have wK := full_disjoint ![K,T,W] ful (i:=2) (j:=0) (by decide)
    have ef := stable_seat_with_coseat_catalogue v hp mx norep K T W ful atLeast
      payT payW (BankListed K {(P,Q)}) cat
      (kout T tK aT) (kout W wK aW)
    rcases old.exhaust _ ful ef with q | y
    · have h : W = Q := congrFun q 2
      exact aW (h ▸ Subset.rfl)
    · exact miss 0 (congrFun y 0).symm
  have cash := chooser U us
  rcases le_total (val (v 1) U) (val (v 1) V) with l | r
  · have cVb : hB ≤ val (v 1) V := (max_eq_right l) ▸ cash
    exact finish V U dc.symm ((union_comm V U).trans join) nV nU cVb cU l uv
  · have cUb : hB ≤ val (v 1) U := (max_eq_left r) ▸ cash
    exact finish U V dc join nU nV cUb cV r vu

theorem rigid_fork_leaf_low (v : Price) (hp : Positive v)
    {b : ℝ} (mx : MaximalPotential v b)
    (K P Q : Finset G) (Y : Bills)
    (old : ExhaustivePair v (![K,P,Q] : Bills) Y) (miss : ∀ i, Y i ≠ K)
    (atLeast : b ≤ val (v 0) K) (cheap : val (v 0) P < b)
    (rigid : RigidOn v 2 ![K,P,Q]) (bQ : Accepts v 1 ![K,P,Q] 2)
    {hC : ℝ} (cHead : MaxPhysicalHead (v 2) K hC) :
    val (v 2) P < hC := by
  by_contra! pD
  have pq := full_disjoint ![K,P,Q] old.fullX (i:=1) (j:=2) (by decide)
  have PP := bank_pool_old_complement K P Q old.fullX
  have ds : P ⊆ bankPool K := PP ▸ subset_union_left
  have dr : bankPool K \ P = Q := by
    rw [←PP]
    ext g
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨Or.inr h,
      fun p => disjoint_left.mp pq p h⟩⟩
  have pn : P.Nonempty := nonempty_receipts v hp _ old.fullX old.fairX 1
  have qn : Q.Nonempty := nonempty_receipts v hp _ old.fullX old.fairX 2
  have kn : K.Nonempty := nonempty_receipts v hp _ old.fullX old.fairX 0
  obtain ⟨r,rr⟩ := max_physical_head_exists (v 2) Q qn
  obtain ⟨hB,bb⟩ := max_physical_head_exists (v 1) K kn
  obtain ⟨g,gg,ge⟩ := bb.1
  have hbP := old.fairX 1 0 g gg
  have hbQ := bQ 0 g gg
  have qp : hC ≤ val (v 2) Q :=
    (max_physical_head_le_whole _ (fun g => (hp 2 g).le) cHead).trans
      ((rigid_max_head_above_others v hp ![K,P,Q] 2 rigid rr 0 (by decide)).le.trans
        (max_physical_head_le_whole _ (fun g => (hp 2 g).le) rr))
  have sum : val (v 1) (bankPool K) = val (v 1) P + val (v 1) Q := by
    rw [←PP]; exact sum_union pq
  have both : 2*hB ≤ val (v 1) (bankPool K) := by
    change val (v 1) (K.erase g) ≤ val (v 1) P at hbP
    change val (v 1) (K.erase g) ≤ val (v 1) Q at hbQ
    linarith
  exact unique_rigid_leaf_forbids_raw v hp mx K P Q Y old miss atLeast cheap
    rigid P ds pn (dr.symm ▸ qn) cHead.2 bb.2 pD (dr.symm ▸ qp)
    (TwoRow.chooser_floor (v 1) (fun g => (hp 1 g).le) _ _ (Or.inr both))

theorem no_double_pure_fork_at_maxima (v : Price) (hp : Positive v)
    {b₀ b₁ : ℝ} (m₀ : MaximalPotential v b₀)
    (m₁ : MaximalPotential (rowPrice (Equiv.swap 0 1) v) b₁)
    (K P Q : Finset G) (Y : Bills)
    (old : ExhaustivePair v (![K,P,Q] : Bills) Y)
    (noc : NoCommonPackets ![K,P,Q] Y)
    (rigid : RigidOn v 2 ![K,P,Q])
    (a₀ : AttainsQuote v 0 ![K,P,Q] b₀)
    (a₁ : AttainsQuote v 1 ![K,P,Q] b₁)
    (no₀ : ¬ Accepts v 0 ![K,P,Q] 1) (no₁ : ¬ Accepts v 1 ![K,P,Q] 0) :
    False := by
  obtain ⟨a,na,pa,qa⟩ := a₀
  obtain ⟨t,nt,pt,qt⟩ := a₁
  have ea : a=2 := by fin_cases a <;> first | rfl | contradiction
  have et : t=2 := by fin_cases t <;> first | rfl | contradiction
  subst a; subst t
  have cc₀ : val (v 0) P < b₀ := qa ▸
    nonaccepted_below_accepted_pair v ![K,P,Q] 0 2 1 (old.fairX 0) pa no₀
  have cc₁ : val (v 1) K < b₁ := qt ▸
    nonaccepted_below_accepted_pair v ![K,P,Q] 1 2 0 (old.fairX 1) pt no₁
  have at₀ : b₀ ≤ val (v 0) K := qa ▸ min_le_left _ _
  have at₁ : b₁ ≤ val (v 1) P := qt ▸ min_le_left _ _
  obtain ⟨a,ma⟩ := max_physical_head_exists (v 2) K
    (nonempty_receipts v hp _ old.fullX old.fairX 0)
  obtain ⟨t,mt⟩ := max_physical_head_exists (v 2) P
    (nonempty_receipts v hp _ old.fullX old.fairX 1)
  have low₀ := rigid_fork_leaf_low v hp m₀ K P Q Y old
    (fun i h => noc 0 i h.symm) at₀ cc₀ rigid pt ma
  let p : Equiv.Perm Agent := Equiv.swap 0 1
  let w := rowPrice p v
  have flip : reorder (![K,P,Q] : Bills) p = ![P,K,Q] := by
    funext j
    fin_cases j <;> rfl
  have os : ExhaustivePair w (![P,K,Q] : Bills) (reorder Y p) := flip ▸ old.relabel p
  have p0 : p 0 = 1 := rfl
  have p1 : p 1 = 0 := rfl
  have p2 : p 2 = 2 := rfl
  have r₂ : RigidOn w 2 ![P,K,Q] := by
    intro j j₂ wj
    have oldj : Accepts v 2 ![K,P,Q] (p j) := by
      have j' : Accepts w 2 (reorder ![K,P,Q] p) j := flip ▸ wj
      simpa only [Accepts,w,rowPrice,p2] using
        (accepts_reorder w 2 ![K,P,Q] p j).mp j'
    exact rigid (p j) (p2 ▸ p.injective.ne j₂) oldj
  have aa : Accepts w 1 ![P,K,Q] 2 := by
    rw [←flip]
    exact (accepts_reorder w 1 ![K,P,Q] p 2).mpr
      (by simpa only [Accepts,w,rowPrice,p1,p2] using pa)
  have low₁ := rigid_fork_leaf_low w (fun i => hp (p i)) m₁ P K Q (reorder Y p) os
    (fun i h => noc 1 (p i) h.symm) at₁ cc₁ r₂ aa mt
  have aup := max_physical_head_le_whole _ (fun g => (hp 2 g).le) ma
  have tup := max_physical_head_le_whole _ (fun g => (hp 2 g).le) mt
  change val (v 2) K < t at low₁
  linarith

end AllocationTheory.AllInventory
