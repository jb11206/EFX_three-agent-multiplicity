import MinimumMultiplicity.AllocationTheory.RigidPath
import MinimumMultiplicity.AllocationTheory.ChartDoubleFloor
import MinimumMultiplicity.AllocationTheory.RotationNoCross
import MinimumMultiplicity.AllocationTheory.RigidWidthAssembly
import MinimumMultiplicity.AllocationTheory.RotationTwinForward
import MinimumMultiplicity.Stationary.StrictStraightTransfer
import MinimumMultiplicity.InventoryTheorem.MaximalShadow
import MinimumMultiplicity.AllocationTheory.ChartMarkedPorts

namespace AllocationTheory.AllInventory
open Finset
variable {m : Nat}
local notation "G" => Fin (m+3)
local notation "Price" => Agent → G → ℝ
local notation "Bills" => Agent → Finset G

theorem stationary_strict_old_straight_cash (v : Price) {b : Agent → ℝ}
    (P K Q : Finset G) (Y : Bills) (c : QuotePair v b ![P,K,Q] Y)
    (yK : Y 1=K) (rareP : ∀ i, Y i≠P) (kp : K≠P)
    (aFloor : b 0≤val (v 0) P) (aCheap : val (v 0) K<b 0)
    (bRigid : RigidOn v 2 ![P,K,Q])
    (cExact : val (v 1) P=b 1) (cBig : b 1<val (v 1) K)
    (cLowQ : val (v 1) Q≤b 1)
    (cHighOld : ∀ i,
      (b 1<val (v 1) ((![P,K,Q] : Bills) i) → (![P,K,Q] : Bills) i=K) ∧
      (b 1<val (v 1) (Y i) → Y i=K))
    {a d : ℝ} (am : MaxPhysicalHead (v 0) P a) (bm : MaxPhysicalHead (v 2) P d) :
    val (v 0) (K∪Q)<2*a := by
  classical
  by_contra! plenty
  have ne : (![P,K,Q] : Bills) ≠ Y := fun same => rareP 0 (congrFun same.symm 0)
  have ex := c.exhaustive ne
  have trivialRow : rowPrice (Equiv.swap (0 : Agent) 0) v=v := by
    funext i g
    change v ((Equiv.swap (0 : Agent) 0) i) g=v i g
    simp
  have ma : MaximalPotential v (b 0) := by
    have h : MaximalPotential (rowPrice (Equiv.swap (0 : Agent) 0) v) (b 0) := c.max 0
    simpa only [trivialRow] using h
  have nX := nonempty_receipts v c.pos _ c.fullX c.fairX
  obtain ⟨hC,hCm⟩ := max_physical_head_exists (v 1) P (nX 0)
  obtain ⟨⟨D,ds,dn,dr,dD,dE⟩,_,_⟩ :=
    rigid_path_no_triangle v c.pos ma P K Q Y ex rareP aFloor aCheap bRigid bm hCm
  let S := bankPool P
  obtain ⟨U,us,_,_,bu,bv,uv,vu⟩ := TwoRow.balance (v 2) (fun g => (c.pos 2 g).le)
    S D ds dn dr
  let V := S \ U
  have dm : d≤min (val (v 2) D) (val (v 2) (S \ D)) := le_min dD dE
  have paidU : d≤val (v 2) U := dm.trans bu
  have paidV : d≤val (v 2) V := dm.trans bv
  have dUV : Disjoint U V := disjoint_left.mpr fun x xu xv => (mem_sdiff.mp xv).2 xu
  have uve : U ∪ V = S := union_sdiff_of_subset us
  have bp : K∪Q = S := bank_pool_old_complement P K Q c.fullX
  have total : val (v 0) U+val (v 0) V=val (v 0) (K∪Q) := by
    rw [bp,←uve]
    unfold val
    rw [Finset.sum_union dUV]
  obtain ⟨hq,hqm⟩ := max_physical_head_exists (v 2) Q (nX 2)
  obtain ⟨q,qQ,qeq⟩ := hqm.1
  have rk : val (v 2) K < hq := rigid_max_head_above_others v c.pos ![P,K,Q]
    2 bRigid hqm 1 (by decide)
  have leftCompl (H J : Finset G) (dis : Disjoint H J)
      (cover : H∪J=S) (hasQ : Q⊆H) : J⊆K := by
    intro g gj
    have gs : g∈S := cover ▸ mem_union_right H gj
    rcases mem_union.mp (bp.symm ▸ gs) with inK|inQ
    · exact inK
    · exact False.elim (disjoint_left.mp dis (hasQ inQ) gj)
  have noQ (H J : Finset G) (dis : Disjoint H J)
      (cover : H∪J=S) (pay : TwoRow.Pays (v 2) J H) : ¬Q⊆H := by
    intro sub
    have opp := leftCompl H J dis cover sub
    have heads : val (v 2) (Q.erase q)≤val (v 2) J :=
      (head_mono (v 2) (fun g => (c.pos 2 g).le) sub q).trans (pay q (sub qQ))
    have lim := val_mono (v 2) (fun g => (c.pos 2 g).le) opp
    exact (not_lt_of_ge ((qeq ▸ heads).trans lim)) rk
  have qu := noQ U V dUV uve vu
  have qv := noQ V U dUV.symm ((union_comm V U).trans uve) uv
  have grouped (H J : Finset G) (dis : Disjoint H J) (cover : H∪J=S)
      (hK : K⊆H) (qH : ¬Q⊆H) (qJ : ¬Q⊆J)
      (jPaid : d≤val (v 2) J) (pay : TwoRow.Pays (v 2) J H) : False := by
    let Z : Bills := ![P,H,J]
    have zf : Full Z := full_from_bank_pool dis cover
    have js : J⊆Q := by
      intro g gj
      have gs : g∈S := cover ▸ mem_union_right H gj
      rcases mem_union.mp (bp.symm ▸ gs) with inK|inQ
      · exact False.elim (disjoint_left.mp dis (hK inK) gj)
      · exact inQ
    have cc : val (v 1) K ≤ val (v 1) H := val_mono _ (fun g => (c.pos 1 g).le) hK
    have cQ : val (v 1) J≤val (v 1) Q := val_mono _ (fun g => (c.pos 1 g).le) js
    have ac : Accepts v 1 Z 1 := by
      intro i g gg
      fin_cases i
      · exact (val_erase_le _ (fun x => (c.pos 1 x).le) g P gg).trans
          (cExact ▸ cBig.le.trans cc)
      · exact val_erase_le _ (fun x => (c.pos 1 x).le) g H gg
      · exact (val_erase_le _ (fun x => (c.pos 1 x).le) g J gg).trans
          (cQ.trans (cLowQ.trans (cBig.le.trans cc)))
    have ab : Accepts v 2 Z 2 := by
      intro i g gg
      fin_cases i
      · exact (bm.2 g gg).trans jPaid
      · exact pay g gg
      · exact val_erase_le _ (fun x => (c.pos 2 x).le) g J gg
    exact unique_paid_leaf_cut_impossible v c.pos ma P K Q H J Y ex rareP
      aFloor aCheap zf qH qJ ac ab
  by_cases ku : K⊆U
  · exact grouped U V dUV uve ku qu qv paidV vu
  by_cases kv : K⊆V
  · exact grouped V U dUV.symm ((union_comm V U).trans uve) kv qv qu paidU uv
  have fresh (H J : Finset G) (dis : Disjoint H J) (cover : H∪J=S)
      (kH : ¬K⊆H) (kJ : ¬K⊆J) (more : val (v 0) J≤val (v 0) H)
      (cashA : a≤val (v 0) H) (cashB : d≤val (v 2) J)
      (pay : TwoRow.Pays (v 2) J H) : False := by
    let Z : Bills := ![H,P,J]
    have z0 : Full (![P,H,J] : Bills) := full_from_bank_pool dis cover
    let r : Equiv.Perm Agent := Equiv.swap 0 1
    have zz : reorder (![P,H,J] : Bills) r = Z := by
      funext i
      fin_cases i <;> rfl
    have zf : Full Z := zz ▸ full_reorder _ z0 r
    have aa : Accepts v 0 Z 0 := by
      intro i g gg
      fin_cases i
      · exact val_erase_le _ (fun x => (c.pos 0 x).le) g H gg
      · exact (am.2 g gg).trans cashA
      · exact (val_erase_le _ (fun x => (c.pos 0 x).le) g J gg).trans more
    have bb : Accepts v 2 Z 2 := by
      intro i g gg
      fin_cases i
      · exact pay g gg
      · exact (bm.2 g gg).trans cashB
      · exact val_erase_le _ (fun x => (c.pos 2 x).le) g J gg
    have out : ∀ j≠1, Accepts v j Z j := by
      intro j j1
      fin_cases j
      · exact aa
      · exact False.elim (j1 rfl)
      · exact bb
    let L := fun F : Finset G => ∃ i, F=(![P,K,Q] : Bills) i ∨ F=Y i
    have listed : OnlyReceipts v L := by
      intro W wf we i
      rcases c.exclusive W wf we with bx|by'
      · exact ⟨i,Or.inl (congrFun bx i)⟩
      · exact ⟨i,Or.inr (congrFun by' i)⟩
    have excludes : ∀ j≠1, ∀ F : Finset G, F⊆Z j → L F → val (v 1) F≤b 1 := by
      intro j j1 F sub listedF
      by_contra! high
      have eq : F=K := by
        obtain ⟨i,hx|hy⟩ := listedF
        · exact hx.trans ((cHighOld i).1 (hx ▸ high))
        · exact hy.trans ((cHighOld i).2 (hy ▸ high))
      fin_cases j
      · exact kH (eq ▸ sub)
      · exact j1 rfl
      · exact kJ (eq ▸ sub)
    have fair := stable_receipt v c.pos 1 (c.max 1) Z zf out cExact.ge L listed excludes
    rcases c.exclusive Z zf fair with x|y
    · exact kp (congrFun x 1).symm
    · exact kp ((congrFun y 1).trans yK).symm
  rcases le_total (val (v 0) V) (val (v 0) U) with au|av
  · exact fresh U V dUV uve ku kv au (by linarith only [total,au,plenty]) paidV vu
  · exact fresh V U dUV.symm ((union_comm V U).trans uve) kv ku av
      (by linarith only [total,av,plenty]) paidU uv

end AllocationTheory.AllInventory

namespace AllocationTheory.AllInventory
open Finset
variable {m : Nat}
local notation "G" => Fin (m+3)
local notation "Price" => Agent → G → ℝ
local notation "Bills" => Agent → Finset G

theorem stationary_strict_middle_seed (v : Price) {b : Agent → ℝ}
    (K Q F : Finset G) (Y : Bills) (c : QuotePair v b ![K,Q,F] Y)
    (yF : Y 2=F) (rareK : ∀ i, Y i≠K)
    (yMove : ¬ Y 1 ⊆ Q)
    (wQ : 2≤Q.card) (wF : 2≤F.card)
    (bOwn : b 0=val (v 0) K) (bAbove : b 0<val (v 0) F)
    (cOwn : b 2=val (v 2) Q) (cAbove : b 2<val (v 2) F)
    (cGrant : Accepts v 2 ![K,Q,F] 1) (rigid : RigidOn v 1 ![K,Q,F]) :
    ∃ f∈F, val (v 2) (F.erase f)≤b 2 ∧
      (∀ t∈Q,val (v 2) (Q.erase t)<val (v 2) (F.erase f)) ∧
      val (v 1) (F.erase f)≤val (v 1) K ∧
      (∀ t∈Q,val (v 1) (Q.erase t)≤val (v 1) K+v 1 t) ∧
      ∃ R : Finset G, R⊆Q ∧ 2≤R.card ∧ val (v 2) R<v 2 f := by
  classical
  have neq : (![K,Q,F] : Bills)≠Y := fun eq => rareK 0 (congrFun eq.symm 0)
  have ex : ExhaustivePair v ![K,Q,F] Y :=
    ⟨c.fullX,c.fairX,c.fullY,c.fairY,neq,c.exclusive⟩
  have hp := c.pos
  have nX := nonempty_receipts v hp _ c.fullX c.fairX
  have triv : rowPrice (Equiv.swap (0 : Agent) 0) v=v := by
    funext i g
    change v ((Equiv.swap (0 : Agent) 0) i) g=v i g
    simp
  have ma : MaximalPotential v (b 0) := by
    have h : MaximalPotential (rowPrice (Equiv.swap (0 : Agent) 0) v) (b 0) := c.max 0
    simpa only [triv] using h
  obtain ⟨hQ,hQmax⟩ := max_physical_head_exists (v 1) Q (nX 1)
  obtain ⟨q,qQ,qEq⟩ := hQmax.1
  have qm : MaxPhysicalHead (v 1) Q (val (v 1) (Q.erase q)) := qEq.symm ▸ hQmax
  obtain ⟨hK,hKmax⟩ := max_physical_head_exists (v 1) K (nX 0)
  obtain ⟨hF,hFmax⟩ := max_physical_head_exists (v 2) F (nX 2)
  obtain ⟨f,fF,fEq⟩ := hFmax.1
  have fm : MaxPhysicalHead (v 2) F (val (v 2) (F.erase f)) := fEq.symm ▸ hFmax
  obtain ⟨hA,hAmax⟩ := max_physical_head_exists (v 1) F (nX 2)
  have nq : (Q.erase q).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem qQ]
    omega
  have nf : (F.erase f).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem fF]
    omega
  let D := insert q K
  let E := Q.erase q
  let Z : Bills := ![D,E,F]
  have bc := full_named_cut (![K,Q,F] : Bills) c.fullX (2:Agent) 1 0
    (by decide) (by decide) (by decide)
  have newCut : FloorTrim.Cut univ F D E := shift_atom_across_cut bc qQ
  have zEq : namedCut 2 0 1 F D E=Z := by
    funext i
    fin_cases i <;> rfl
  have zf : Full Z := zEq ▸ namedCut_full 2 0 1 (by decide) (by decide) (by decide) F D E newCut
  have dq : Disjoint K Q := full_disjoint ![K,Q,F] c.fullX (by decide : (0:Agent)≠1)
  have qK : q∉K := fun qk => disjoint_left.mp dq qk qQ
  have rigidK : val (v 1) K < val (v 1) E :=
    rigid_max_head_above_others v hp ![K,Q,F] 1 rigid qm 0 (by decide)
  have rigidF : val (v 1) F < val (v 1) E :=
    rigid_max_head_above_others v hp ![K,Q,F] 1 rigid qm 2 (by decide)
  have fee : val (v 1) E<hK+v 1 q := by
    by_contra! fail
    have grow : val (v 0) K≤val (v 0) D :=
      val_mono _ (fun x => (hp 0 x).le) (subset_insert q K)
    have sender : Accepts v 0 Z 0 := by
      intro i g gg
      fin_cases i
      · exact val_erase_le _ (fun x => (hp 0 x).le) g D gg
      · exact ((head_mono (v 0) (fun x => (hp 0 x).le) (erase_subset q Q) g).trans
          (c.fairX 0 1 g (mem_of_mem_erase gg))).trans grow
      · exact (c.fairX 0 2 g gg).trans grow
    have donor : Accepts v 1 Z 1 := by
      intro i g gg
      fin_cases i
      · exact (added_head_bound (v 1) K q qK hKmax g gg).trans
          (max_le rigidK.le fail)
      · exact val_erase_le _ (fun x => (hp 1 x).le) g E gg
      · exact (val_erase_le _ (fun x => (hp 1 x).le) g F gg).trans rigidF.le
    have others : ∀ i≠2, Accepts v i Z i := by
      intro i n
      fin_cases i
      · exact sender
      · exact donor
      · exact False.elim (n rfl)
    have ze := strict_receipt v hp 2 (c.max 2) Z zf others cAbove
    rcases c.exclusive Z zf ze with hx|hy
    · have imp : q∈E := by
        change q∈Z 1
        rw [hx]
        exact qQ
      exact (mem_erase.mp imp).1 rfl
    · exact yMove ((congrFun hy 1) ▸ erase_subset q Q)
  have eqD : val (v 1) D = v 1 q+val (v 1) K := val_insert _ _ _ qK
  have kh : hK≤val (v 1) K := max_physical_head_le_whole _ (fun x => (hp 1 x).le) hKmax
  have fh : hA≤val (v 1) F := max_physical_head_le_whole _ (fun x => (hp 1 x).le) hAmax
  have bothD : hA≤val (v 1) D := by
    linarith only [eqD,kh,fh,rigidF,fee]
  have bothE : hA≤val (v 1) E := fh.trans rigidF.le
  have fg : namedCut 0 1 2 F D E=(![F,D,E] : Bills) := by
    funext i
    fin_cases i <;> rfl
  have fullF : Full (![F,D,E] : Bills) := fg ▸ namedCut_full 0 1 2 (by decide) (by decide) (by decide)
    F D E newCut
  have pool : D∪E=bankPool F := bank_pool_old_complement F D E fullF
  have ds : D⊆bankPool F := pool ▸ subset_union_left
  have comp : bankPool F \ D=E := by
    rw [←pool]
    ext x
    constructor
    · intro xx
      exact (mem_union.mp (mem_sdiff.mp xx).1).resolve_left (mem_sdiff.mp xx).2
    · intro xx
      exact mem_sdiff.mpr ⟨mem_union_right D xx,fun d => disjoint_left.mp newCut.de d xx⟩
  have kf : K≠F :=
    (receipt_injective v hp _ c.fullX c.fairX).ne (by decide : (0:Agent)≠2)
  have yf0 : Y 0≠F := by
    intro h
    exact (by decide : (0:Agent)≠2)
      ((receipt_injective v hp _ c.fullY c.fairY) (h.trans yF.symm))
  have short := fresh_raw_cut_forces_chooser_budget v hp ma ex F kf yf0 bAbove D ds
    (insert_nonempty _ _) (comp.symm ▸ nq) hAmax.2 fm.2 bothD (comp.symm ▸ bothE)
  have cp : K∪Q=bankPool F := bank_pool_old_complement F K Q (rotated_kqf_full K Q F c.fullX)
  have short' : val (v 2) (K∪Q)<2*val (v 2) (F.erase f) := cp.symm ▸ short
  have cheap : val (v 2) K < val (v 2) (F.erase f) := by
    have sum : val (v 2) (bankPool F)=val (v 2) K+val (v 2) Q := by
      rw [←cp]
      exact sum_union dq
    have qBuy := cGrant 2 f fF
    change val (v 2) (F.erase f)≤val (v 2) Q at qBuy
    linarith only [short,sum,qBuy]
  have dom := crossed_leaf_heads_dominate v hp ma K Q F Y ex kf yf0 bAbove rigid
    q qQ qm hKmax fee fm short'
  have cash : val (v 2) (F.erase f)≤b 2 := cOwn.symm ▸ cGrant 2 f fF
  have cb := rigid_crossed_c_budget v hp ma K Q F Y ex rareK bOwn.le rigid cGrant
    q f qQ fF nf nq qm
  have dc : val (v 1) (F.erase f)≤val (v 1) K := by
    linarith only [cb,fee,kh]
  have rc (t : G) (ht : t∈Q) : val (v 1) (Q.erase t)≤val (v 1) K+v 1 t := by
    have qmin := min_atom_of_max_head (v 1) Q q qQ qm t ht
    linarith only [fee,kh,qmin,qm.2 t ht]
  have qf : Disjoint Q F := full_disjoint ![K,Q,F] c.fullX (by decide : (1:Agent)≠2)
  have fq := qf.symm
  have qOutF : q∉F := fun ins => disjoint_left.mp qf qQ ins
  have first : val (v 2) Q<val (v 2) (insert q (F.erase f)) := by
    have erase := val_erase (v 2) q Q qQ
    have insert := val_insert (v 2) q (F.erase f) (fun z => qOutF (mem_of_mem_erase z))
    linarith only [erase,insert,dom q qQ]
  have bankH (g : G) (hg : g∈K) : val (v 2) (K.erase g)≤val (v 2) (insert q (F.erase f)) := by
    have up : val (v 2) (F.erase f)≤val (v 2) (insert q (F.erase f)) :=
      val_mono _ (fun x => (hp 2 x).le) (subset_insert q (F.erase f))
    exact ((val_erase_le _ (fun x => (hp 2 x).le) g K hg).trans cheap.le).trans up
  have bad := rigid_swap_forces_leaf_rival_failure v hp ma K Q F Y ex rareK bOwn.le rigid cGrant
    q f qQ fF nf nq qm bankH
  obtain ⟨_,t,tt,seed⟩ := actual_swap_forces_marked_pair_fee (v 2) (fun x => (hp 2 x).le)
    F Q fq f q fF qQ nf nq fm (cOwn ▸ cash) first bad
  have ntq := (mem_erase.mp tt).1
  refine ⟨f,fF,cash,dom,dc,rc,{q,t},?_,?_,?_⟩
  · exact insert_subset qQ (singleton_subset_iff.mpr (mem_of_mem_erase tt))
  · simp [Ne.symm ntq]
  · simpa [val,Ne.symm ntq] using seed

end AllocationTheory.AllInventory

namespace AllocationTheory.AllInventory
open Finset
variable {m : Nat}
local notation "G" => Fin (m+3)
local notation "Price" => Agent → G → ℝ
local notation "Bills" => Agent → Finset G

theorem stationary_strict_marked_crossed (v : Price) (d : Agent → ℝ)
    (P Q K S T : Finset G) (c : QuotePair v d (![P,Q,K] : Bills) ![S,T,K])
    (markA : AttainsQuote v 0 ![P,Q,K] (d 0)) (markC : AttainsQuote v 2 ![P,Q,K] (d 2))
    (markB : AttainsQuote v 1 ![S,T,K] (d 1)) (ck : d 2 < val (v 2) K)
    (miss : ∀ i, (![S,T,K] : Bills) i≠P) (pS : ¬P⊆S) (tQ : ¬T⊆Q)
    (wQ : 2≤Q.card) (wK : 2≤K.card) : False := by
  let X : Bills := ![P,Q,K]
  let Y : Bills := ![S,T,K]
  have old : ExhaustivePair v X Y :=
    ⟨c.fullX,c.fairX,c.fullY,c.fairY,fun e=>miss 0 (congrFun e 0).symm,c.exclusive⟩
  obtain ⟨rig,highB,branch⟩ :=
    stationary_opposed_straight_or_middle v c.pos c.gen P Q K S T old
      (c.max 0) (c.max 1) markA markC markB miss pS tQ
  have low (I : Bills) (fI : Full I) (eI : EFX v I) (same : I 2=K)
      (j : Agent) (j2 : j≠2) : val (v 2) (I j)≤d 2 := by
    have pick : ∀ i : Agent,i≠2 → ∃ o : Agent,o≠2 ∧ o≠i := by decide
    obtain ⟨o,o2,oj⟩ := pick j j2
    have cap := row_one_outsider_price_cap v c.pos 2 j o
      (Ne.symm j2) (Ne.symm o2) (Ne.symm oj) I fI (c.max 2) (eI o)
    rw [same] at cap
    exact cap.resolve_left (not_le_of_gt ck)
  rcases branch with straight|middle
  · obtain ⟨ap,cheap,cP,grant⟩ := straight
    have nX := nonempty_receipts v c.pos X c.fullX c.fairX
    have kp : K≠P :=
      (receipt_injective v c.pos X c.fullX c.fairX).ne (by decide : (2:Agent)≠0)
    obtain ⟨a,am⟩ := max_physical_head_exists (v 0) P (nX 0)
    obtain ⟨h,hm⟩ := max_physical_head_exists (v 1) P (nX 0)
    let r := flip12
    let w := rowPrice r v
    have xEq : reorder X r=(![P,K,Q] : Bills) := by
      funext i
      fin_cases i <;> rfl
    have wc : QuotePair w (d∘r) ![P,K,Q] (reorder Y r) := xEq ▸ c.labelling r
    have wr : RigidOn w 2 ![P,K,Q] := xEq ▸ (rigid_rotate_iff v r X 2).mpr rig
    have miss' : ∀ j, (reorder Y r) j≠P := fun j => miss (r j)
    have cEq : val (v 2) P=d 2 := le_antisymm (low X c.fullX c.fairX rfl 0 (by decide)) cP
    have cLow : val (v 2) Q≤d 2 := low X c.fullX c.fairX rfl 1 (by decide)
    have only (I : Bills) (fI : Full I) (eI : EFX v I) (same : I 2=K)
        (j : Agent) (hi : d 2<val (v 2) (I j)) : I j=K := by
      by_cases j2 : j=2
      · exact j2 ▸ same
      · exact False.elim ((not_le_of_gt hi) (low I fI eI same j j2))
    have cOld : ∀ i,
      ((d∘r) 1<val (w 1) ((![P,K,Q] : Bills) i) → (![P,K,Q] : Bills) i=K) ∧
      ((d∘r) 1<val (w 1) ((reorder Y r) i) → (reorder Y r) i=K) := by
      intro i
      rw [←xEq]
      exact ⟨only X c.fullX c.fairX rfl (r i),only Y c.fullY c.fairY rfl (r i)⟩
    have sh := stationary_strict_old_straight_cash w P K Q (reorder Y r) wc
      rfl miss' kp ap cheap wr cEq ck cLow cOld am hm
    exact stationary_strict_straight_from_cash v d P Q K S T c ck miss tQ rig
      ap cheap cP highB grant a am sh
  · obtain ⟨aExact,aStrict,cQ,grant,_⟩ := middle
    have cExact : d 2=val (v 2) Q := le_antisymm cQ (low X c.fullX c.fairX rfl 1 (by decide))
    obtain ⟨f,fK,aK,da,kc,dc,seed⟩ :=
      stationary_strict_middle_seed v P Q K Y c rfl miss tQ wQ wK
        aExact.symm aStrict cExact ck grant rig
    let r := leafRotation
    let w := rowPrice r v
    have m0 : RowPotential w 0 (d 2) := (row_potential_reprice v r 0 (d 2)).mpr (c.max 2)
    have m1 : RowPotential w 1 (d 0) := (row_potential_reprice v r 1 (d 0)).mpr (c.max 0)
    have fullZ : Full (![K,P,Q] : Bills) := rotated_kqf_full P Q K c.fullX
    exact maximal_shadow_impossible w (fun i => c.pos (r i))
      ((row_zero_is_maximal w _).mp m0) m1 K P Q fullZ f fK cExact aExact.symm
      aK da kc dc seed

end AllocationTheory.AllInventory
