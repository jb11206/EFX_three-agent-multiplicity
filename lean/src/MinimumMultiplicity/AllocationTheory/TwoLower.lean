import MinimumMultiplicity.AllocationTheory.TwoAllInventory
namespace AllocationTheory.AllInventory
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "P" => (Agent → G → ℝ)
local notation "B" => (Agent → Finset G)

theorem flip12_admissible (v : P) (X : B) : Admissible (rowPrice flip12 v) X ↔ Admissible v X := by
  unfold Admissible;change (_ ∧ _ ∧ _ ∧ (Accepts v 2 X 2 ∨ Accepts v 1 X 2)) ↔ _
  rw [or_comm];rfl

theorem alternate_under_unique_at (v : P) (hp : Positive v)
    (gen : DistinctRow (v 0)) (u : UniqueAt v 0) : Alternate v 0 := by
  classical
  by_contra no
  have hn : ∀ i g, 0 ≤ v i g := fun i g => (hp i g).le
  obtain ⟨X,hX,_,hxy,hmax⟩ := maximal_admissible_ordered v hp gen
  have failed := failed_matching_pattern (fun i p => Accepts v i X p)
    hX.2.1 hX.2.2.1 hX.2.2.2 (exists_accepts v hn 1 X) (exists_accepts v hn 2 X)
    (fun hm => no (matched_alternate v X hX hm))
  obtain ⟨g₁,m₁,_,_,y₁⟩ := least_head_dominates v hp X 1 failed.1.1 failed.1.2.1 failed.1.2.2
  obtain ⟨g₂,m₂,_,_,y₂⟩ := least_head_dominates v hp X 2 failed.2.1 failed.2.2.1 failed.2.2.2
  have move (i : Agent) (ii : i=1 ∨ i=2) (g : G) (mg : g∈X 2)
      (y : val (v i) (X 1) < val (v i) ((X 2).erase g)) :
      val (v i) ((X 2).erase g) < val (v i) (insert g (X 0)) := by
    by_contra neg
    obtain ⟨W,ad,inc⟩ := first_case_improves v hp X hX hxy i ii g mg y (le_of_not_gt neg)
    exact (not_lt_of_ge (hmax W ad)) inc
  have t₁ := move 1 (Or.inl rfl) g₁ m₁ y₁
  have t₂ := move 2 (Or.inr rfl) g₂ m₂ y₂
  have out₁ : SecondTerminal v (X 1) := by
    rcases second_case_or_improves v hp X hX hxy g₁ g₂ m₁ m₂ y₁ y₂ t₁ t₂ with H|⟨W,ad,inc⟩
    · exact H
    · exact False.elim ((not_lt_of_ge (hmax W ad)) inc)
  let w := rowPrice flip12 v
  have aw : Admissible w X := (flip12_admissible v X).mpr hX
  have out₂ : SecondTerminal w (X 1) := by
    rcases second_case_or_improves w (fun i g => hp (flip12 i) g) X aw hxy
        g₂ g₁ m₂ m₁ y₂ y₁ t₂ t₁ with H|⟨W,ad,inc⟩
    · exact H
    · exact False.elim ((not_lt_of_ge (hmax W ((flip12_admissible v W).mp ad))) inc)
  exact terminal_collision_at v hp (X 1) u out₁ out₂

theorem alternate_under_unique (v : P) (hp : Positive v)
    (gen : DistinctRow (v 0)) (u : Unique v) : Alternate v 0 :=
  alternate_under_unique_at v hp gen (fun X Y fx ex fy ey _ => u X Y fx ex fy ey)

theorem nontrivial_matching (R : Agent → Agent → Prop) (self : ∀ i, R i i)
    (alt : ∀ i, ∃ j, j≠i ∧ R i j) :
    ∃ p : Equiv.Perm Agent, (∃ i, p i≠i) ∧ ∀ i, R i (p i) := by
  obtain ⟨a,an,ac⟩ := alt 0
  obtain ⟨b,bn,bc⟩ := alt 1
  obtain ⟨c,cn,cc⟩ := alt 2
  fin_cases a <;> fin_cases b <;> fin_cases c
  · exact False.elim (an rfl)
  · exact False.elim (an rfl)
  · exact False.elim (an rfl)
  · exact False.elim (an rfl)
  · exact False.elim (an rfl)
  · exact False.elim (an rfl)
  · exact False.elim (an rfl)
  · exact False.elim (an rfl)
  · exact False.elim (an rfl)
  · refine ⟨Equiv.ofBijective ![1,0,2] (by decide),⟨0,by decide⟩,?_⟩
    intro i;fin_cases i
    · exact ac
    · exact bc
    · exact self 2
  · refine ⟨Equiv.ofBijective ![1,0,2] (by decide),⟨0,by decide⟩,?_⟩
    intro i;fin_cases i
    · exact ac
    · exact bc
    · exact self 2
  · exact False.elim (cn rfl)
  · exact False.elim (bn rfl)
  · exact False.elim (bn rfl)
  · exact False.elim (bn rfl)
  · refine ⟨Equiv.ofBijective ![1,2,0] (by decide),⟨0,by decide⟩,?_⟩
    intro i;fin_cases i
    · exact ac
    · exact bc
    · exact cc
  · refine ⟨Equiv.ofBijective ![0,2,1] (by decide),⟨1,by decide⟩,?_⟩
    intro i;fin_cases i
    · exact self 0
    · exact bc
    · exact cc
  · exact False.elim (cn rfl)
  · refine ⟨Equiv.ofBijective ![2,1,0] (by decide),⟨0,by decide⟩,?_⟩
    intro i;fin_cases i
    · exact ac
    · exact self 1
    · exact cc
  · refine ⟨Equiv.ofBijective ![2,0,1] (by decide),⟨0,by decide⟩,?_⟩
    intro i;fin_cases i
    · exact ac
    · exact bc
    · exact cc
  · exact False.elim (cn rfl)
  · exact False.elim (bn rfl)
  · exact False.elim (bn rfl)
  · exact False.elim (bn rfl)
  · refine ⟨Equiv.ofBijective ![2,1,0] (by decide),⟨0,by decide⟩,?_⟩
    intro i;fin_cases i
    · exact ac
    · exact self 1
    · exact cc
  · refine ⟨Equiv.ofBijective ![0,2,1] (by decide),⟨1,by decide⟩,?_⟩
    intro i;fin_cases i
    · exact self 0
    · exact bc
    · exact cc
  · exact False.elim (cn rfl)

theorem not_unique (v : P) (hp : Positive v) (gen : ∀ i, DistinctRow (v i)) : ¬Unique v := by
  intro u
  obtain ⟨X,full,fair⟩ := positive_generic_efx v hp (gen 0)
  have alt (i : Agent) : ∃ j, j≠i ∧ Accepts v i X j := by
    let p : Equiv.Perm Agent := Equiv.swap 0 i
    have a := alternate_under_unique (rowPrice p v) (fun a b => hp (p a) b) (gen (p 0)) (unique_reprice v p u)
    have b := alternate_back v p 0 a
    have pi : p 0=i := Equiv.swap_apply_left ..
    rw [pi] at b
    obtain ⟨Y,fy,ey,j,ji,acc⟩ := b
    exact ⟨j,ji,(u Y X fy ey full fair) ▸ acc⟩
  obtain ⟨p,⟨i,pi⟩,acts⟩ := nontrivial_matching (fun i j => Accepts v i X j) (fun i => fair i) alt
  have same := u (reorder X p) X (full_reorder X full _) (fair_reordered v X p acts) full fair
  exact pi (receipt_injective v hp X full fair (congrFun same i))

end AllocationTheory.AllInventory
