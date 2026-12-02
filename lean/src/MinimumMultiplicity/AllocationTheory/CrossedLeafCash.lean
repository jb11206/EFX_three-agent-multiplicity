import MinimumMultiplicity.AllocationTheory.CrossedBudget

namespace AllocationTheory.AllInventory

open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

theorem rotated_kqf_full (K Q F : Finset G)
    (full : Full (![K,Q,F] : Bills)) : Full (![F,K,Q] : Bills) := by
  let p : Equiv.Perm Agent := Equiv.ofBijective ![2,0,1] (by decide)
  have f : reorder (![K,Q,F] : Bills) p = ![F,K,Q] := by
    funext i; fin_cases i <;> rfl
  exact f ▸ full_reorder _ full p

theorem crossed_cash_forces_leaf_shortfall (v : Price) (hp : Positive v)
    {b : ℝ} (mx : MaximalPotential v b) {X Y : Bills} (old : ExhaustivePair v X Y)
    (F U V : Finset G) (xF : X 0 ≠ F) (yF : Y 0 ≠ F)
    (hi : b < val (v 0) F) (full : Full (![F,U,V] : Bills))
    (cu : Accepts v 1 ![F,U,V] 1) {a : ℝ}
    (heads : ∀ g ∈ F, val (v 2) (F.erase g) ≤ a)
    (low : val (v 2) U + val (v 2) V < 2 * a) : val (v 2) V < a := by
  by_contra! hV
  have hU : val (v 2) U < a := by linarith
  have nA := fun g => (hp 2 g).le
  have av : Accepts v 2 ![F,U,V] 2 := by
    intro i g hg;fin_cases i
    · exact (heads g hg).trans hV
    · exact (val_erase_le _ nA _ _ hg).trans (hU.le.trans hV)
    · exact val_erase_le _ nA _ _ hg
  exact fresh_physical_full_cut_impossible v hp mx old F U V xF yF hi full cu av

theorem crossed_leaf_heads_dominate (v : Price) (hp : Positive v)
    {b : ℝ} (mx : MaximalPotential v b)
    (K Q F : Finset G) (Y : Bills)
    (old : ExhaustivePair v (![K,Q,F] : Bills) Y)
    (kf : K ≠ F) (miss : Y 0 ≠ F) (high : b < val (v 0) F)
    (rigid : RigidOn v 1 ![K,Q,F]) (q : G) (qQ : q ∈ Q)
    (qmax : MaxPhysicalHead (v 1) Q (val (v 1) (Q.erase q)))
    {c a : ℝ} (kmax : MaxPhysicalHead (v 1) K c)
    (fee : val (v 1) (Q.erase q) < c + v 1 q)
    (af : MaxPhysicalHead (v 2) F a)
    (short : val (v 2) (K ∪ Q) < 2*a) :
    ∀ t ∈ Q, val (v 2) (Q.erase t) < a := by
  intro t tQ
  let U := insert t K
  let V := Q.erase t
  have dis := full_disjoint ![K,Q,F] old.fullX (i:=0) (j:=1) (by decide)
  have tK : t ∉ K := fun tk => disjoint_left.mp dis tk tQ
  have d : Disjoint U V := by
    refine disjoint_left.mpr ?_
    intro z zu zv
    rcases mem_insert.mp zu with rfl | zk
    · exact (mem_erase.mp zv).1 rfl
    · exact disjoint_left.mp dis zk (mem_erase.mp zv).2
  have e : U ∪ V = K ∪ Q := by
    ext z
    by_cases zt : z=t
    · subst z; simp [U,V,tQ]
    · simp [U,V,zt]
  have pool := bank_pool_old_complement F K Q (rotated_kqf_full K Q F old.fullX)
  have full : Full (![F,U,V] : Bills) := full_from_bank_pool d (e.trans pool)
  have nC := fun z => (hp 1 z).le
  let H := val (v 1) (Q.erase q)
  have cFee : H < val (v 1) U := by
    change H < val (v 1) (insert t K)
    rw [val_insert _ _ _ tK]
    have kt := max_physical_head_le_whole _ nC kmax
    have qt := min_atom_of_max_head (v 1) Q q qQ qmax t tQ
    change H < c + v 1 q at fee
    linarith
  have Fcheap : val (v 1) F < H :=
    rigid_max_head_above_others v hp ![K,Q,F] 1 rigid qmax 2 (by decide)
  have cAccept : Accepts v 1 ![F,U,V] 1 := by
    intro i g hg;fin_cases i
    · exact (val_erase_le _ nC _ _ hg).trans (Fcheap.trans cFee).le
    · exact val_erase_le _ nC _ _ hg
    · have h := head_mono (v 1) nC (erase_subset t Q) g
      exact h.trans ((qmax.2 g (mem_erase.mp hg).2).trans cFee.le)
  have sum : val (v 2) U + val (v 2) V = val (v 2) (K ∪ Q) := by
    rw [←e]; exact (sum_union d).symm
  exact crossed_cash_forces_leaf_shortfall v hp mx old F U V kf miss high
    full cAccept af.2 (sum.symm ▸ short)

theorem crossed_leaf_first_margin (v : Price) (hp : Positive v)
    {b : ℝ} (mx : MaximalPotential v b)
    (K Q F : Finset G) (Y : Bills)
    (old : ExhaustivePair v (![K,Q,F] : Bills) Y)
    (kf : K ≠ F) (miss : Y 0 ≠ F) (high : b < val (v 0) F)
    (rigid : RigidOn v 1 ![K,Q,F]) (q p : G) (qQ : q ∈ Q) (pK : p ∈ K)
    (qmax : MaxPhysicalHead (v 1) Q (val (v 1) (Q.erase q)))
    (fee : val (v 1) (Q.erase q) < val (v 1) (K.erase p) + v 1 q)
    {a : ℝ} (af : MaxPhysicalHead (v 2) F a)
    (short : val (v 2) (K ∪ Q) < 2*a) :
    val (v 2) Q - a < v 2 q := by
  let U := insert q (K.erase p)
  let V := insert p (Q.erase q)
  let H := val (v 1) (Q.erase q)
  have nC := fun z => (hp 1 z).le
  have nt := full_disjoint ![K,Q,F] old.fullX (i:=0) (j:=1) (by decide)
  have offK : q ∉ K := fun a => disjoint_left.mp nt a qQ
  have offQ : p ∉ Q := fun a => disjoint_left.mp nt pK a
  have nq : q ∉ K.erase p := fun t => offK (mem_erase.mp t).2
  have np : p ∉ Q.erase q := fun t => offQ (mem_erase.mp t).2
  have dsf : Disjoint U V := by
    refine disjoint_left.mpr ?_
    intro z zu zv
    rcases mem_insert.mp zu with rfl | zK
    · rcases mem_insert.mp zv with e | e
      · exact offK (e.symm ▸ pK)
      · exact (mem_erase.mp e).1 rfl
    · rcases mem_insert.mp zv with rfl | zz
      · exact (mem_erase.mp zK).1 rfl
      · exact disjoint_left.mp nt (mem_erase.mp zK).2 (mem_erase.mp zz).2
  have join : U ∪ V = K ∪ Q := by
    ext g
    by_cases z : g=q
    · subst g; simp [U,V,qQ]
    by_cases w : g=p
    · subst g; simp [U,V,pK]
    · simp [U,V,z,w]
  have full : Full (![F,U,V] : Bills) := full_from_bank_pool dsf
    (join.trans (bank_pool_old_complement F K Q (rotated_kqf_full K Q F old.fullX)))
  have Fcheap : val (v 1) F < H :=
    rigid_max_head_above_others v hp ![K,Q,F] 1 rigid qmax 2 (by decide)
  have Kcheap : val (v 1) K < H :=
    rigid_max_head_above_others v hp ![K,Q,F] 1 rigid qmax 0 (by decide)
  have eqK := val_erase (v 1) p K pK
  have cheap : v 1 p ≤ v 1 q := by
    change val (v 1) K < val (v 1) (Q.erase q) at Kcheap
    linarith
  have freshU : H < val (v 1) U := by
    change H < val (v 1) (insert q (K.erase p)); rw [val_insert _ _ _ nq]
    change H < val (v 1) (K.erase p) + v 1 q at fee
    linarith
  have paid : Accepts v 1 ![F,U,V] 1 := by
    intro i g hg;fin_cases i
    · exact (val_erase_le _ nC _ _ hg).trans (Fcheap.trans freshU).le
    · exact val_erase_le _ nC _ _ hg
    · exact (cheaper_replace_preserves_heads (v 1) Q (Q.erase q) q p
        qQ offQ cheap qmax.2 g hg).trans freshU.le
  have sum : val (v 2) U + val (v 2) V = val (v 2) (K ∪ Q) := by
    rw [←join]; exact (sum_union dsf).symm
  have below := crossed_cash_forces_leaf_shortfall v hp mx old F U V kf miss high
    full paid af.2 (sum.symm ▸ short)
  change val (v 2) (insert p (Q.erase q)) < a at below
  rw [val_insert _ _ _ np] at below
  have eq := val_erase (v 2) q Q qQ
  linarith [hp 2 p]

theorem crossed_whole_leaf_strict (w : G → ℝ)
    (F Q : Finset G) (f q : G) (fF : f ∈ F) (qQ : q ∈ Q)

    (hDom : ∀ t ∈ Q, val w (Q.erase t) < val w (F.erase f))
    (atom : w q < w f) : val w Q < val w F := by
  have eqQ := val_erase w q Q qQ
  have eqF := val_erase w f F fF
  have dom := hDom q qQ
  linarith

end AllocationTheory.AllInventory
