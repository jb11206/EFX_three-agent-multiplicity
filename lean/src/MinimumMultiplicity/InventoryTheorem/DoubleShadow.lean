import MinimumMultiplicity.InventoryTheorem.MaximalShadow
import MinimumMultiplicity.AllocationTheory.ChartMarkedPorts

namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

theorem double_path_maximal_shadow
    (v : Price) (hp : Positive v) (genB : DistinctRow (v 1))
    {bA bB : ℝ} (ma : MaximalPotential v bA)
    (mb : MaximalPotential (rowPrice (Equiv.swap 0 1) v) bB)
    (F P Q : Finset G) (Y : Bills)
    (old : ExhaustivePair v (![F,P,Q] : Bills) Y)
    (missF : ∀ i, Y i ≠ F) (missP : ∀ i, Y i ≠ P)
    (nonbare : 2 ≤ F.card)
    (attA : AttainsQuote v 0 ![F,P,Q] bA)
    (attB : AttainsQuote v 1 ![F,P,Q] bB)
    (noAP : ¬Accepts v 0 ![F,P,Q] 1) (rigid : RigidOn v 2 ![F,P,Q]) : False := by
  have cc := actual_double_path_cash v hp genB ma mb F P Q Y old missF missP nonbare attA attB noAP rigid
  obtain ⟨ha,hm,_,domA⟩ := cc.leafHeadDom
  obtain ⟨f,fF,hf⟩ := hm.1
  have fm : MaxPhysicalHead (v 0) F (val (v 0) (F.erase f)) := hf.symm ▸ hm
  have dom : ∀ t∈Q, val (v 0) (Q.erase t) < val (v 0) (F.erase f) := hf.symm ▸ domA
  obtain ⟨q,qQ,qm,_,qc⟩ := cc.rigidMin
  obtain ⟨i,in0,ia,iq⟩ := attA
  have i2 : i=2 := by fin_cases i <;> first | rfl | contradiction
  subst i
  have ownA : bA ≤ val (v 0) F := iq ▸ min_le_left _ _
  have lowP : val (v 0) P < bA := iq ▸
    nonaccepted_below_accepted_pair v ![F,P,Q] 0 2 1 (old.fairX 0) ia noAP
  have cash : val (v 0) (F.erase f) ≤ val (v 0) Q := ia 0 f fF
  have nF : (F.erase f).Nonempty := by
    apply card_pos.mp
    have dec := card_erase_add_one (s:=F) fF
    omega
  have nQ : (Q.erase q).Nonempty := by
    have dec := card_erase_add_one (s:=Q) qQ
    have wide := cc.width
    apply card_pos.mp
    omega
  obtain ⟨hP,hPm⟩ := max_physical_head_exists (v 2) P
    (nonempty_receipts v hp _ old.fullX old.fairX 1)
  obtain ⟨p,pP,hpP⟩ := hPm.1
  have pm : MaxPhysicalHead (v 2) P (val (v 2) (P.erase p)) := hpP.symm ▸ hPm
  have fee := crossed_rigid_fee_from_donation v hp ma F P Q Y old missF ownA lowP rigid q qQ qm pm
  let r := senderRotation
  let w := rowPrice r v
  let Z := reorder Y r
  have wp : Positive w := fun i => hp (r i)
  have exactB : bB ≤ val (v 1) P := cc.exactB.le
  have mB : MaximalPotential w bB := by
    have e : rowPrice flip12 (rowPrice (Equiv.swap 0 1) v) = w := by
      funext i g; fin_cases i <;> rfl
    exact e ▸ maximum_swap_outsiders _ mb
  have xx : reorder (![F,P,Q] : Bills) r = ![P,Q,F] := by funext i; fin_cases i <;> rfl
  have oe : ExhaustivePair w (![P,Q,F] : Bills) Z := xx ▸ old.relabel r
  have rig : RigidOn w 1 ![P,Q,F] := xx ▸
    (rigid_rotate_iff v r ![F,P,Q] 1).mpr rigid
  have alt : Accepts w 2 ![P,Q,F] 1 := xx ▸
    (rigid_accepts_row_rename v r ![F,P,Q] 2 1).mpr ia
  have fq : Disjoint F Q := full_disjoint _ old.fullX (i:=0) (j:=2) (by decide)
  have qn : q ∉ F.erase f := fun h => disjoint_left.mp fq (mem_of_mem_erase h) qQ
  have high : val (v 0) Q < val (v 0) (insert q (F.erase f)) := by
    linarith [dom q qQ,val_erase (v 0) q Q qQ,val_insert (v 0) q _ qn]
  have cheaper : ∀ g ∈ P, val (v 0) (P.erase g) ≤ val (v 0) (insert q (F.erase f)) := by
    intro g gg
    exact (val_erase_le _ (fun x => (hp 0 x).le) g P gg).trans
      ((lowP.trans_eq cc.exactA).trans high).le
  have failed := rigid_swap_forces_leaf_rival_failure w wp mB P Q F Z oe
    (fun j => missP (r j)) exactB rig alt q f qQ fF nF nQ qm cheaper
  obtain ⟨_,d,dd,debt⟩ := actual_swap_forces_marked_pair_fee (v 0) (fun x => (hp 0 x).le) F Q fq
    f q fF qQ nF nQ fm cash high failed
  have dQ := mem_of_mem_erase dd
  have dq : d≠q := (mem_erase.mp dd).1
  have seed : ∃ T : Finset G, T⊆Q ∧ 2≤T.card ∧ val (v 0) T < v 0 f := by
    refine ⟨{q,d},?_,?_,?_⟩
    · exact insert_subset qQ (singleton_subset_iff.mpr dQ)
    · simp [dq.symm]
    · simpa [val,dq.symm] using debt
  have fmC := qc f fF
  have pC := val_erase_le (v 2) (fun x => (hp 2 x).le) p P pP
  have cCash : val (v 2) (F.erase f) ≤ val (v 2) P := by linarith
  have cDom : ∀ t∈Q, val (v 2) (Q.erase t) ≤ val (v 2) P + v 2 t := by
    intro t ht
    linarith [qm.2 t ht,min_atom_of_max_head (v 2) Q q qQ qm t ht]
  exact maximal_shadow_impossible v hp ma mb F P Q old.fullX f fF cc.exactA cc.exactB
    (cash.trans_eq cc.exactA.symm) dom cCash cDom seed

theorem no_double_pure_fork_with_unique_receipts (v : Price) (hp : Positive v)
    {b₀ b₁ : ℝ} (m₀ : MaximalPotential v b₀)
    (m₁ : MaximalPotential (rowPrice (Equiv.swap 0 1) v) b₁)
    (K P Q : Finset G) (Y : Bills)
    (old : ExhaustivePair v (![K,P,Q] : Bills) Y)
    (missK : ∀ i, Y i ≠ K) (missP : ∀ i, Y i ≠ P)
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
    missK at₀ cc₀ rigid pt ma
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
    (fun i => missP (p i)) at₁ cc₁ r₂ aa mt
  have aup := max_physical_head_le_whole _ (fun g => (hp 2 g).le) ma
  have tup := max_physical_head_le_whole _ (fun g => (hp 2 g).le) mt
  change val (v 2) K < t at low₁
  linarith

private theorem unique_board_permutation {v : Price} {X Y : Bills} (hp : Positive v)
    (e : ExhaustivePair v X Y) (miss : ∀ j, X 0 ≠ Y j)
    (r : Equiv.Perm Agent) (i : Agent) (mi : r i ≠ i)
    (accept : ∀ j, Accepts v j X (r j)) : False := by
  rcases e.exhaust (reorder X r) (full_reorder X e.fullX r)
      (fair_reordered v X r accept) with x | y
  · exact mi (receipt_injective v hp X e.fullX e.fairX (congrFun x i))
  · have hh := congrFun y (r.symm 0)
    exact miss _ (by simpa [reorder] using hh)

private theorem unique_board_reciprocal {v : Price} {X Y : Bills} (hp : Positive v)
    (e : ExhaustivePair v X Y) (miss : ∀ j, X 0 ≠ Y j)
    (i j : Agent) (ij : i≠j) (a : Accepts v i X j) (b : Accepts v j X i) : False := by
  apply unique_board_permutation hp e miss (Equiv.swap i j) i
    (by rw [Equiv.swap_apply_left]; exact ij.symm)
  intro t
  by_cases ti : t=i
  · subst t; rwa [Equiv.swap_apply_left]
  by_cases tj : t=j
  · subst t; rwa [Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne ti tj]
  exact e.fairX t

private theorem unique_board_rigid {v : Price} {X Y : Bills} (hp : Positive v)
    (e : ExhaustivePair v X Y) (miss : ∀ j, X 0 ≠ Y j)
    (f0 : ∃ j, j ≠ 0 ∧ Accepts v 0 X j) (f1 : ∃ j, j ≠ 1 ∧ Accepts v 1 X j) :
    RigidOn v 2 X := by
  intro t nt d
  obtain ⟨i,ni,a⟩ := f0
  obtain ⟨j,nj,b⟩ := f1
  have ri : i = 1 ∨ i = 2 := by fin_cases i <;> simp_all
  have rj : j = 0 ∨ j = 2 := by fin_cases j <;> simp_all
  have rt : t = 0 ∨ t = 1 := by fin_cases t <;> simp_all
  have c01 := unique_board_reciprocal hp e miss 0 1 (by decide)
  have c02 := unique_board_reciprocal hp e miss 0 2 (by decide)
  have c12 := unique_board_reciprocal hp e miss 1 2 (by decide)
  rcases ri with rfl | rfl <;> rcases rj with rfl | rfl <;> rcases rt with rfl | rfl
  · exact c01 a b
  · exact c01 a b
  · exact unique_board_permutation hp e miss
      (Equiv.ofBijective ![1,2,0] (by decide)) 0 (by decide)
      (by intro i; fin_cases i <;> assumption)
  · exact c12 b d
  · exact c02 a d
  · exact unique_board_permutation hp e miss
      (Equiv.ofBijective ![2,0,1] (by decide)) 0 (by decide)
      (by intro i; fin_cases i <;> assumption)
  · exact c02 a d
  · exact c12 b d

private theorem real_attainment {v : Price} {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (i : Agent) (a : FloorAlternate v i X (b i)) :
    AttainsQuote v i X (b i) := by
  obtain ⟨j,jn,ac,lo,hi⟩ := a
  exact ⟨j,jn,ac,le_antisymm
    (row_potential_ge_acceptable_pair v i (c.max i) X c.fullX c.fairX j jn ac)
    (le_min lo hi)⟩

private theorem row_zero_max {v : Price} {b : ℝ} (r : RowPotential v 0 b) :
    MaximalPotential v b := by
  apply (maximal_potential_fixed_primary v (Equiv.swap 0 0) (Equiv.swap_apply_left ..) b).mp
  exact r

private theorem path_shape_impossible {v : Price} {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (e : X ≠ Y)
    (wide : 2 ≤ (X 0).card) (miss0 : ∀ j, X 0 ≠ Y j) (miss1 : ∀ j, X 1 ≠ Y j)
    (a0 : AttainsQuote v 0 X (b 0)) (a1 : AttainsQuote v 1 X (b 1))
    (ban : ¬Accepts v 0 X 1) (rig : RigidOn v 2 X) : False := by
  let F := X 0
  let P := X 1
  let Q := X 2
  have eq : (![F,P,Q] : Bills) = X := by funext i; fin_cases i <;> rfl
  have stock : ExhaustivePair v (![F,P,Q] : Bills) Y := by
    rw [eq]
    exact ⟨c.fullX,c.fairX,c.fullY,c.fairY,e,c.exclusive⟩
  exact double_path_maximal_shadow v c.pos (c.gen 1) (row_zero_max (c.max 0))
    (c.max 1) F P Q Y stock (fun j => (miss0 j).symm) (fun j => (miss1 j).symm)
    wide (eq ▸ a0) (eq ▸ a1) (eq ▸ ban) (eq ▸ rig)

private theorem raw_two_attainers {v : Price} {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (e : X ≠ Y)
    (wide : ∀ i, 2≤(X i).card)
    (miss0 : ∀ j, X 0 ≠ Y j) (miss1 : ∀ j, X 1 ≠ Y j)
    (a0 : FloorAlternate v 0 X (b 0)) (a1 : FloorAlternate v 1 X (b 1)) : False := by
  have stock : ExhaustivePair v X Y := ⟨c.fullX,c.fairX,c.fullY,c.fairY,e,c.exclusive⟩
  have att0 := real_attainment c 0 a0
  have att1 := real_attainment c 1 a1
  have rigid := unique_board_rigid c.pos stock miss0 (attains_flexible att0) (attains_flexible att1)
  by_cases ab : Accepts v 0 X 1
  · have noBA : ¬Accepts v 1 X 0 := fun ba =>
      unique_board_reciprocal c.pos stock miss0 0 1 (by decide) ab ba
    let r : Equiv.Perm Agent := Equiv.swap 0 1
    let v' := rowPrice r v
    let X' := reorder X r
    let Y' := reorder Y r
    have c' : QuotePair v' (b ∘ r) X' Y' := c.labelling r
    have e' : X' ≠ Y' := (stock.relabel r).different
    have wg : 2≤(X' 0).card := wide 1
    have m0 : ∀ j, X' 0 ≠ Y' j := fun j => miss1 (r j)
    have m1 : ∀ j, X' 1 ≠ Y' j := fun j => miss0 (r j)
    have a' : FloorAlternate v' 0 X' ((b ∘ r) 0) := row_alternate_relabel v r 0 X _ a1
    have b' : FloorAlternate v' 1 X' ((b ∘ r) 1) := row_alternate_relabel v r 1 X _ a0
    have ban : ¬Accepts v' 0 X' 1 := fun h =>
      noBA ((rigid_accepts_row_rename v r X 0 1).mp h)
    have rg : RigidOn v' 2 X' := (rigid_rotate_iff v r X 2).mpr rigid
    exact path_shape_impossible c' e' wg m0 m1 (real_attainment c' 0 a') (real_attainment c' 1 b') ban rg
  · by_cases ba : Accepts v 1 X 0
    · exact path_shape_impossible c e (wide 0) miss0 miss1 att0 att1 ab rigid
    · let F := X 0
      let P := X 1
      let Q := X 2
      have eq : (![F,P,Q] : Bills) = X := by funext i; fin_cases i <;> rfl
      exact no_double_pure_fork_with_unique_receipts v c.pos (row_zero_max (c.max 0)) (c.max 1)
        F P Q Y (eq ▸ stock) (fun j => (miss0 j).symm) (fun j => (miss1 j).symm)
        (eq ▸ rigid) (eq ▸ att0) (eq ▸ att1) (eq ▸ ab) (eq ▸ ba)

private theorem vector_perm : ∀ i j t : Agent, i≠j → i≠t → j≠t →
    Function.Bijective (![i,j,t] : Agent → Agent) := by decide

theorem two_unique_attainments_impossible {v : Price} {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (e : X ≠ Y) (i j : Agent) (ij : i≠j)
    (wide : ∀ a,2≤(X a).card) (missI : ∀ a, X i ≠ Y a) (missJ : ∀ a, X j ≠ Y a)
    (mi : FloorAlternate v i X (b i)) (mj : FloorAlternate v j X (b j)) : False := by
  have third : ∃ t : Agent, i≠t ∧ j≠t :=
    (by decide : ∀ a b : Agent, ∃ t : Agent, a≠t ∧ b≠t) i j
  obtain ⟨t,it,jt⟩ := third
  let r := Equiv.ofBijective ![i,j,t] (vector_perm i j t ij it jt)
  exact raw_two_attainers (c.labelling r)
    ((show ExhaustivePair v X Y from ⟨c.fullX,c.fairX,c.fullY,c.fairY,e,c.exclusive⟩).relabel r).different
    (fun a=>wide (r a)) (fun a=>missI (r a)) (fun a=>missJ (r a))
    (row_alternate_relabel v r 0 X (b i) mi) (row_alternate_relabel v r 1 X (b j) mj)

theorem no_common_exact_pair_impossible {v : Price} {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (e : X ≠ Y) (wwX : ∀ a,2≤(X a).card)
    (wwY : ∀ a,2≤(Y a).card) (noc : NoCommonPackets X Y) : False := by
  have cY : QuotePair v b Y X := ⟨c.pos,c.gen,c.fullY,c.fullX,c.fairY,c.fairX,c.max,
    fun i => (c.matched i).symm,fun Z f z => (c.exclusive Z f z).symm⟩
  have left := fun i j ij => two_unique_attainments_impossible c e i j ij wwX (noc i) (noc j)
  have right := fun i j ij => two_unique_attainments_impossible cY e.symm i j ij wwY
    (fun a => (noc a i).symm) (fun a => (noc a j).symm)
  rcases c.matched 0 with x0 | y0 <;> rcases c.matched 1 with x1 | y1
  · exact left 0 1 (by decide) x0 x1
  · rcases c.matched 2 with x2|y2
    · exact left 0 2 (by decide) x0 x2
    · exact right 1 2 (by decide) y1 y2
  · rcases c.matched 2 with x2|y2
    · exact left 1 2 (by decide) x1 x2
    · exact right 0 2 (by decide) y0 y2
  · exact right 0 1 (by decide) y0 y1

end AllocationTheory.AllInventory
