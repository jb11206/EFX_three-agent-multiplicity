import MinimumMultiplicity.Stationary.OpposedMarkGraph
namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

theorem stationary_strict_straight_from_cash (v : Price) (d:Agent→ℝ)
    (P Q K S T : Finset G) (c: QuotePair v d (![P,Q,K] : Bills) ![S,T,K])
    (highCK:d 2<val (v 2) K) (miss : ∀ i, (![S,T,K] : Bills) i≠P)
    (tQ : ¬T⊆Q) (rig:RigidOn v 1 ![P,Q,K])
    (ap:d 0≤val (v 0) P) (cheap:val (v 0) K<d 0) (cP:d 2≤val (v 2) P)
    (highBQ:d 1<val (v 1) Q) (cGrant:Accepts v 2 ![P,Q,K] 0)
    (a:ℝ) (am:MaxPhysicalHead (v 0) P a) (short0:val (v 0) (K∪Q)<2*a) : False := by
  let X:Bills:=![P,Q,K]
  let Y:Bills:=![S,T,K]
  have old: ExhaustivePair v X Y:=⟨c.fullX,c.fairX,c.fullY,c.fairY,fun e=>miss 0 (congrFun e 0).symm,c.exclusive⟩
  have pk:P≠K:=(receipt_injective v c.pos X c.fullX c.fairX).ne (by decide:(0:Agent)≠2)
  have rare:T≠Q:=fun e=>tQ (e ▸ Subset.rfl)
  let r:=flip12
  let w:=rowPrice r v
  have wx:reorder X r=(![P,K,Q] : Bills):=by funext i;fin_cases i <;> rfl
  have old':ExhaustivePair w ![P,K,Q] (reorder Y r):=wx ▸ old.relabel r
  have wm:MaximalPotential w (d 0):=maximum_swap_outsiders v ((row_zero_is_maximal v _).mp (c.max 0))
  have wr:RigidOn w 2 ![P,K,Q]:=wx ▸ (rigid_rotate_iff v r X 2).mpr rig
  have miss' : ∀j,(reorder Y r) j≠P:=fun j=>miss (r j)
  have n:=nonempty_receipts v c.pos X c.fullX c.fairX
  obtain ⟨p,pP,pe⟩:=am.1
  obtain ⟨f,fm⟩:=max_physical_head_exists (v 0) Q (n 1)
  obtain ⟨t,tQ',te⟩:=fm.1
  obtain ⟨h,hm⟩:=max_physical_head_exists (v 1) Q (n 1)
  obtain ⟨q,qQ,qe⟩:=hm.1
  obtain ⟨u,um⟩:=max_physical_head_exists (v 1) K (n 2)
  obtain ⟨z,zK,ze⟩:=um.1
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
  have onlyK (I:Bills) (full:Full I) (fair:EFX v I) (same:I 2=K) :
      ∀ i, d 2<val (v 2) (I i) → I i=K := by
    intro i big
    by_cases eq:i=2
    · exact eq ▸ same
    have third : ∀ i:Agent,i≠2 → ∃ o:Agent,o≠2 ∧ o≠i:=by decide
    obtain ⟨o,no2,noi⟩:=third i eq
    have cap:=row_one_outsider_price_cap v c.pos 2 i o (Ne.symm eq) (Ne.symm no2) (Ne.symm noi) I full (c.max 2) (fair o)
    rw [same] at cap
    exact False.elim (cap.elim (not_le_of_gt highCK) (not_le_of_gt big))
  exact stationary_straight_swap_impossible v P Q K Y c rfl pk t z tQ' zK tn zn am hm short0 rh hP.le cheaper paid cP (fun _ i=>⟨onlyK X c.fullX c.fairX rfl i, onlyK Y c.fullY c.fairY rfl i⟩)
end AllocationTheory.AllInventory
