import MinimumMultiplicity.AllocationTheory.RigidWidthAssembly

namespace AllocationTheory.AllInventory

open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

theorem maximum_swap_outsiders (v : Price) {b : ℝ} (m : MaximalPotential v b) :
    MaximalPotential (rowPrice flip12 v) b := by
  have admissible (T : Bills) : Admissible (rowPrice flip12 v) T ↔ Admissible v T := by
    change (Full T ∧ Accepts v 0 T 0 ∧ Accepts v 0 T 1 ∧
      (Accepts v 2 T 2 ∨ Accepts v 1 T 2)) ↔ _
    exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.symm⟩,
      fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.symm⟩⟩
  obtain ⟨T,ad,eq,hi⟩ := m
  exact ⟨T,(admissible T).mpr ad,eq,fun U uh => hi U ((admissible U).mp uh)⟩

noncomputable abbrev senderRotation : Equiv.Perm Agent :=
  Equiv.ofBijective ![1,2,0] (by decide)

theorem rigid_accepts_row_rename (v : Price) (p : Equiv.Perm Agent)
    (X : Bills) (i j : Agent) :
    Accepts (rowPrice p v) i (reorder X p) j ↔ Accepts v (p i) X (p j) := by
  constructor
  · intro ac
    exact (accepts_reorder (rowPrice p v) i X p j).mp ac
  · intro ac
    exact (accepts_reorder (rowPrice p v) i X p j).mpr ac

theorem rigid_rotate_iff (v : Price) (p : Equiv.Perm Agent) (X : Bills) (i : Agent) :
    RigidOn (rowPrice p v) i (reorder X p) ↔ RigidOn v (p i) X := by
  constructor
  · intro z j ji nj
    apply z (p.symm j)
    · intro same
      exact ji (by rw [←same,Equiv.apply_symm_apply])
    · apply (rigid_accepts_row_rename v p X i (p.symm j)).mpr
      simpa only [Equiv.apply_symm_apply] using nj
  · intro old j ji cj
    exact old (p j) (p.injective.ne ji) ((rigid_accepts_row_rename v p X i j).mp cj)

structure ActualDoublePathCash (v : Price) (F P Q : Finset G) (bA bB : ℝ) : Prop where
  width : 4 ≤ Q.card
  exactA : bA = val (v 0) Q
  exactB : bB = val (v 1) P
  leafStrict : val (v 0) Q < val (v 0) F
  senderStrict : val (v 1) P < val (v 1) F
  chooserDeficit : ∃ h, MaxPhysicalHead (v 1) F h ∧ val (v 1) (P ∪ Q) < 2 * h
  notTriangle : ¬Accepts v 1 ![F,P,Q] 2
  rigidMin : ∃ q ∈ Q, MaxPhysicalHead (v 2) Q (val (v 2) (Q.erase q)) ∧
    (∀ x ∈ F, v 0 q < v 0 x) ∧
    (∀ x ∈ F, val (v 2) (F.erase x) + v 2 q ≤ val (v 2) (Q.erase q))
  leafHeadDom : ∃ h, MaxPhysicalHead (v 0) F h ∧
    (∀ x ∈ P, val (v 0) (P.erase x) < h) ∧
    (∀ x ∈ Q, val (v 0) (Q.erase x) < h)
  leafChoiceDeficit : ∃ h, MaxPhysicalHead (v 0) F h ∧ val (v 0) (P ∪ Q) < 2 * h

theorem actual_double_path_cash (v : Price) (hp : Positive v)
    (genB : DistinctRow (v 1))
    {bA bB : ℝ} (ma : MaximalPotential v bA)
    (mb : MaximalPotential (rowPrice (Equiv.swap 0 1) v) bB)
    (F P Q : Finset G) (Y : Bills)
    (old : ExhaustivePair v (![F,P,Q] : Bills) Y)
    (missF : ∀ i, Y i ≠ F) (missP : ∀ i, Y i ≠ P)
    (nonbare : 2 ≤ F.card)
    (attA : AttainsQuote v 0 ![F,P,Q] bA)
    (attB : AttainsQuote v 1 ![F,P,Q] bB)
    (noAP : ¬Accepts v 0 ![F,P,Q] 1) (rigid : RigidOn v 2 ![F,P,Q]) :
    ActualDoublePathCash v F P Q bA bB := by
  obtain ⟨i,in0,ia,iq⟩ := attA
  have i2 : i=2 := by fin_cases i <;> first | rfl | contradiction
  subst i
  have ownA : bA ≤ val (v 0) F := iq ▸ min_le_left _ _
  have lowP : val (v 0) P < bA := iq ▸
    nonaccepted_below_accepted_pair v ![F,P,Q] 0 2 1 (old.fairX 0) ia noAP
  have fNE := nonempty_receipts v hp _ old.fullX old.fairX 0
  have pNE := nonempty_receipts v hp _ old.fullX old.fairX 1
  have qNE := nonempty_receipts v hp _ old.fullX old.fairX 2
  obtain ⟨hC,hCmax⟩ := max_physical_head_exists (v 2) F fNE
  obtain ⟨hB,hBmax⟩ := max_physical_head_exists (v 1) F fNE
  obtain ⟨raw,budgetB,notB2⟩ :=
    rigid_path_no_triangle v hp ma F P Q Y old missF ownA lowP rigid hCmax hBmax
  obtain ⟨j,jn1,ja,jq⟩ := attB
  have j0 : j=0 := by fin_cases j <;> first | rfl | contradiction
  subst j
  have ownB : bB ≤ val (v 1) P := jq ▸ min_le_left _ _
  have valF : bB ≤ val (v 1) F := jq ▸ min_le_right _ _
  have difPF : P ≠ F :=
    (receipt_injective v hp _ old.fullX old.fairX).ne (by decide : (1:Agent)≠0)
  let sw : Equiv.Perm Agent := Equiv.swap 0 1
  let vB := rowPrice sw v
  have xx : reorder (![F,P,Q] : Bills) sw = ![P,F,Q] := by
    funext j
    fin_cases j <;> rfl
  have bOld : ExhaustivePair vB (![P,F,Q] : Bills) (reorder Y sw) := xx ▸ old.relabel sw
  have rigB : RigidOn vB 2 ![P,F,Q] := xx ▸
    (rigid_rotate_iff v sw ![F,P,Q] 2).mpr rigid
  have altB : Accepts vB 1 ![P,F,Q] 2 := xx ▸
    (rigid_accepts_row_rename v sw ![F,P,Q] 1 2).mpr ia
  have bBelow : val (v 1) P ≤ bB :=
    rigid_sender_bank_le_maximum vB (fun j => hp (sw j)) mb P F Q (reorder Y sw) bOld
      (missP (sw 0)) rigB altB
  have exactB : val (v 1) P = bB := le_antisymm bBelow ownB
  have highF : bB < val (v 1) F := by
    by_contra! h
    exact difPF (genB (exactB.trans (le_antisymm h valF).symm))
  let w := rowPrice senderRotation v
  let Y' := reorder Y senderRotation
  have mB : MaximalPotential w bB := by
    have e : rowPrice flip12 vB = w := by
      funext i g; fin_cases i <;> rfl
    exact e ▸ maximum_swap_outsiders vB mb
  have mA : MaximalPotential (rowPrice leafRotation w) bA := by
    have e : v = rowPrice leafRotation w := by
      funext i g; fin_cases i <;> rfl
    exact e ▸ ma
  have whp : Positive w := fun i => hp (senderRotation i)
  have xx' : reorder (![F,P,Q] : Bills) senderRotation = ![P,Q,F] := by
    funext i
    fin_cases i <;> rfl
  have old' : ExhaustivePair w (![P,Q,F] : Bills) Y' := xx' ▸ old.relabel senderRotation
  have rigid' : RigidOn w 1 ![P,Q,F] := xx' ▸
    (rigid_rotate_iff v senderRotation ![F,P,Q] 1).mpr rigid
  have ia' : Accepts w 2 ![P,Q,F] 1 := xx' ▸
    (rigid_accepts_row_rename v senderRotation ![F,P,Q] 2 1).mpr ia
  have missP' : ∀ i, Y' i ≠ P := fun i => missP (senderRotation i)
  have missF' : Y' 0 ≠ F := missF (senderRotation 0)
  obtain ⟨hAF,hAFm⟩ := max_physical_head_exists (v 0) F fNE
  obtain ⟨f,fF,ff⟩ := hAFm.1
  have fm : MaxPhysicalHead (v 0) F (val (v 0) (F.erase f)) := ff.symm ▸ hAFm
  have nF : (F.erase f).Nonempty := by
    apply card_pos.mp
    have dec := card_erase_add_one (s:=F) fF
    omega
  obtain ⟨D,ds,dn,dr,pD,pE⟩ := raw
  have short : val (v 0) (bankPool F) < 2 * hAF :=
    fresh_raw_cut_forces_chooser_budget w whp mB old' F difPF missF' highF
      D ds dn dr hCmax.2 hAFm.2 pD pE
  have split : P ∪ Q = bankPool F := bank_pool_old_complement F P Q old.fullX
  have short' : val (v 0) (P ∪ Q) < 2 * val (v 0) (F.erase f) := by
    rw [split,ff]; exact short
  obtain ⟨hQ,hQmax⟩ := max_physical_head_exists (v 2) Q qNE
  obtain ⟨q,qQ,qq⟩ := hQmax.1
  have qm : MaxPhysicalHead (v 2) Q (val (v 2) (Q.erase q)) := qq.symm ▸ hQmax
  have nQ : (Q.erase q).Nonempty := by
    have hg := rigid_max_head_above_others v hp ![F,P,Q] 2 rigid qm 0 (by decide)
    change val (v 2) F < val (v 2) (Q.erase q) at hg
    by_contra n
    rw [not_nonempty_iff_eq_empty.mp n,val_empty] at hg
    exact (not_lt_of_ge (val_nonneg _ (fun g => (hp 2 g).le) F)) hg
  obtain ⟨hCP,hCPm⟩ := max_physical_head_exists (v 2) P pNE
  obtain ⟨p,pP,pp⟩ := hCPm.1
  have pm : MaxPhysicalHead (v 2) P (val (v 2) (P.erase p)) := pp.symm ▸ hCPm
  have fee := crossed_rigid_fee_from_donation v hp ma F P Q Y old missF
    ownA lowP rigid q qQ qm pm
  have hd := crossed_leaf_heads_dominate w whp mB P Q F Y' old' difPF missF' highF
    rigid' q qQ qm pm fee fm short'
  have one := crossed_leaf_first_margin w whp mB P Q F Y' old' difPF missF' highF
    rigid' q p qQ pP qm fee fm short'
  have small := rigid_crossed_leaf_minimum w whp mB P Q F Y' old' missP' ownB rigid' ia'
    q f qQ fF nF nQ qm
  have leafStrict : val (v 0) Q < val (v 0) F :=
    crossed_whole_leaf_strict (v 0) F Q f q fF qQ hd small
  have eA : bA = val (v 0) Q := by
    change min (val (v 0) F) (val (v 0) Q) = bA at iq
    rw [min_eq_right leafStrict.le] at iq
    exact iq.symm
  have hQF : val (v 0) (F.erase f) ≤ val (v 0) Q := ia 0 f fF
  have dis := full_disjoint ![F,P,Q] old.fullX (i:=1) (j:=2) (by decide)
  have total : val (v 0) (P ∪ Q) = val (v 0) P + val (v 0) Q := sum_union dis
  have cheap : val (v 0) P < val (v 0) (F.erase f) := by
    linarith only [short',total,hQF]
  have wide := crossed_rigid_width_four w whp mB mA P Q F Y' old' missP' ownB
    rigid' ia' q f p qQ fF pP nF nQ qm fm eA one cheap.le fee
  have strictB : val (v 1) P < val (v 1) F := exactB.trans_lt highF
  have Pdom : ∀ t ∈ P, val (v 0) (P.erase t) < val (v 0) (F.erase f) :=
    fun t tt => (val_erase_le _ (fun g => (hp 0 g).le) t P tt).trans_lt cheap
  refine ⟨wide,eA,exactB.symm,leafStrict,strictB,⟨hB,hBmax,budgetB⟩,
    notB2, ⟨q,qQ,qm,?_,?_⟩,⟨_,fm,Pdom,hd⟩,⟨_,fm,short'⟩⟩
  · intro x xx
    have ne : (F.erase x).Nonempty := by
      apply card_pos.mp
      have dec := card_erase_add_one (s:=F) xx
      omega
    exact rigid_crossed_leaf_minimum w whp mB P Q F Y' old' missP' ownB rigid' ia'
      q x qQ xx ne nQ qm
  · intro x xx
    have ne : (F.erase x).Nonempty := by
      apply card_pos.mp
      have dec := card_erase_add_one (s:=F) xx
      omega
    exact rigid_crossed_c_budget w whp mB P Q F Y' old' missP' ownB rigid' ia'
      q x qQ xx ne nQ qm

end AllocationTheory.AllInventory
