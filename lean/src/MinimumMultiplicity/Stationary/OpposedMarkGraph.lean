import MinimumMultiplicity.Stationary.ExactMarkedCrossed
namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
theorem stationary_opposed_straight_or_middle (v : Price) (hp : Positive v) (gen : ∀i,DistinctRow (v i))
    (P Q K S T : Finset G) {a b c : ℝ}
    (old : ExhaustivePair v (![P,Q,K] : Bills) ![S,T,K])
    (mA : RowPotential v 0 a) (mB : RowPotential v 1 b)
    (markA : AttainsQuote v 0 ![P,Q,K] a) (markC : AttainsQuote v 2 ![P,Q,K] c)
    (markB : AttainsQuote v 1 ![S,T,K] b)
    (miss : ∀ i, (![S,T,K] : Bills) i≠P) (pS : ¬P⊆S) (tQ : ¬T⊆Q) :
    RigidOn v 1 ![P,Q,K] ∧ b<val (v 1) Q ∧ ((a≤val (v 0) P ∧ val (v 0) K<a ∧
    c≤val (v 2) P ∧ Accepts v 2 ![P,Q,K] 0) ∨ (val (v 0) P=a ∧ a<val (v 0) K ∧
    c≤val (v 2) Q ∧ Accepts v 2 ![P,Q,K] 1 ∧ RigidOn v 2 ![S,T,K])) := by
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
    exact ⟨rig,highB,Or.inl ⟨ap,cheap,cp,cg⟩⟩
  · change min (val (v 0) P) (val (v 0) K)=a at f
    obtain ⟨l,cl,cg,hc⟩:=markC
    have l1:l=1:=by
      fin_cases l
      · exact False.elim (different_partition_reciprocal hp old noX 0 2 (by decide) ac cg)
      · rfl
      · contradiction
    subst l
    have cq:c≤val (v 2) Q:=hc ▸ min_le_right _ _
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
    exact ⟨rig,highB,Or.inr ⟨le_antisymm pc ap,high,cq,cg,ry⟩⟩

end AllocationTheory.AllInventory
