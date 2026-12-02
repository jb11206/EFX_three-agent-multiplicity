import MinimumMultiplicity.AllocationTheory.DoubleBoardWidth

namespace AllocationTheory.AllInventory

open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

theorem different_partition_old_permutation {v : Price} (hp : Positive v)
    {X Y : Bills} (c : ExhaustivePair v X Y)
    (noc : ∀ p : Equiv.Perm Agent, reorder X p ≠ Y)
    (p : Equiv.Perm Agent) (i : Agent) (ip : p i ≠ i)
    (a : ∀ j, Accepts v j X (p j)) : False := by
  rcases c.exhaust (reorder X p) (full_reorder X c.fullX p)
      (fair_reordered v X p a) with e | e
  · exact ip (receipt_injective v hp X c.fullX c.fairX (congrFun e i))
  · exact noc p e

theorem different_partition_reciprocal {v : Price} (hp : Positive v)
    {X Y : Bills} (c : ExhaustivePair v X Y) (noc : ∀ p : Equiv.Perm Agent, reorder X p ≠ Y)
    (i j : Agent) (ij : i ≠ j) (a : Accepts v i X j) (b : Accepts v j X i) : False := by
  classical
  have move : Equiv.swap i j i ≠ i := by
    rw [Equiv.swap_apply_left]
    exact ij.symm
  apply different_partition_old_permutation hp c noc (Equiv.swap i j) i move
  intro u
  by_cases ui : u = i
  · subst u; rwa [Equiv.swap_apply_left]
  by_cases uj : u = j
  · subst u; rwa [Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne ui uj]
  exact c.fairX u

theorem different_partition_three_flexible {v : Price} (hp : Positive v)
    {X Y : Bills} (c : ExhaustivePair v X Y) (noc : ∀ p : Equiv.Perm Agent, reorder X p ≠ Y)
    (f : ∀ i, ∃ j, j ≠ i ∧ Accepts v i X j) : False := by
  obtain ⟨i,ni,a⟩ := f 0
  obtain ⟨j,nj,b⟩ := f 1
  obtain ⟨t,nt,d⟩ := f 2
  have ri : i = 1 ∨ i = 2 := by fin_cases i <;> simp_all
  have rj : j = 0 ∨ j = 2 := by fin_cases j <;> simp_all
  have rt : t = 0 ∨ t = 1 := by fin_cases t <;> simp_all
  have c01 := different_partition_reciprocal hp c noc 0 1 (by decide)
  have c02 := different_partition_reciprocal hp c noc 0 2 (by decide)
  have c12 := different_partition_reciprocal hp c noc 1 2 (by decide)
  rcases ri with rfl | rfl <;> rcases rj with rfl | rfl <;> rcases rt with rfl | rfl
  · exact c01 a b
  · exact c01 a b
  · exact different_partition_old_permutation hp c noc
      (Equiv.ofBijective ![1,2,0] (by decide)) 0 (by decide)
      (by intro i; fin_cases i <;> assumption)
  · exact c12 b d
  · exact c02 a d
  · exact different_partition_old_permutation hp c noc
      (Equiv.ofBijective ![2,0,1] (by decide)) 0 (by decide)
      (by intro i; fin_cases i <;> assumption)
  · exact c02 a d
  · exact c12 b d

theorem unique_active_double_board_width (v : Price) (hp : Positive v)
    (gen : ∀ i, DistinctRow (v i))
    {bA bB : ℝ} (mA : MaximalPotential v bA)
    (mB : MaximalPotential (rowPrice (Equiv.swap 0 1) v) bB)
    (F P Q : Finset G) (Y : Bills)
    (old : ExhaustivePair v (![F,P,Q] : Bills) Y)
    (missF : ∀ i, Y i ≠ F) (missP : ∀ i, Y i ≠ P)
    (nonF : 2 ≤ F.card) (nonP : 2 ≤ P.card)
    (aA : AttainsQuote v 0 ![F,P,Q] bA) (aB : AttainsQuote v 1 ![F,P,Q] bB) :
    4 ≤ Q.card := by
  classical
  let X : Bills := ![F,P,Q]
  have noPart (p : Equiv.Perm Agent) : reorder X p ≠ Y := by
    intro e
    have q := congrFun e (p.symm 0)
    have rq : reorder X p (p.symm 0) = F := by simp [reorder,X]
    exact missF _ (q.symm.trans rq)
  have rig : RigidOn v 2 X := by
    intro j j₂ ac
    apply different_partition_three_flexible hp old noPart
    intro i
    fin_cases i
    · exact attains_flexible aA
    · exact attains_flexible aB
    · exact ⟨j,j₂,ac⟩
  by_cases ap : Accepts v 0 X 1
  · have noPF : ¬Accepts v 1 X 0 := fun yes =>
      different_partition_reciprocal hp old noPart 0 1 (by decide) ap yes
    let sw : Equiv.Perm Agent := Equiv.swap 0 1
    let w := rowPrice sw v
    let Y' := reorder Y sw
    have he : reorder X sw = ![P,F,Q] := by
      funext i; fin_cases i <;> rfl
    have pair : ExhaustivePair w (![P,F,Q] : Bills) Y' := he ▸ old.relabel sw
    have mg : MaximalPotential (rowPrice (Equiv.swap 0 1) w) bA := by
      have hh : v = rowPrice (Equiv.swap 0 1) w := by funext i g; fin_cases i <;> rfl
      exact hh ▸ mA
    have newA : AttainsQuote w 0 ![P,F,Q] bB := he ▸
      (attains_relabel_iff v 1 X bB sw rfl).mpr aB
    have sw1 : sw 1 = 0 := rfl
    obtain ⟨j,j0,g,eq⟩ := aA
    have newB : AttainsQuote w 1 ![P,F,Q] bA := by
      refine ⟨sw.symm j,?_,?_,?_⟩
      · intro same
        have := congrArg sw same
        exact j0 (by simpa only [Equiv.apply_symm_apply,sw1] using this)
      · have ac := (rigid_accepts_row_rename v sw X 1 (sw.symm j)).mpr (by simpa only [Equiv.apply_symm_apply,sw1] using g)
        exact he ▸ ac
      · rw [←he]
        simpa only [rowPrice,w,reorder,Equiv.apply_symm_apply,sw1] using eq
    have newRig : RigidOn w 2 ![P,F,Q] := he ▸ (rigid_rotate_iff v sw X 2).mpr rig
    have no : ¬Accepts w 0 ![P,F,Q] 1 := fun ac => noPF
      ((rigid_accepts_row_rename v sw X 0 1).mp (he ▸ ac))
    exact (actual_double_path_cash w (fun i => hp (sw i)) (gen 0) mB mg P F Q Y'
      pair (fun i => missP (sw i)) (fun i => missF (sw i))
      nonP newA newB no newRig).width
  · exact (actual_double_path_cash v hp (gen 1) mA mB F P Q Y old
      missF missP nonF aA aB ap rig).width

end AllocationTheory.AllInventory
