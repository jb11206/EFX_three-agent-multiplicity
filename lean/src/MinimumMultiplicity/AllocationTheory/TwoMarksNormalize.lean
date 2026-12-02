import MinimumMultiplicity.AllocationTheory.MatchedMoving
import Mathlib.Algebra.Group.End

namespace AllocationTheory.AllInventory

open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

theorem row_fixed_zero_permutation (p : Equiv.Perm Agent) (h0 : p 0=0) :
    p = 1 ∨ p = flip12 := by
  have n1 : p 1 ≠ 0 := fun h =>
    (by decide : (1 : Agent) ≠ 0) (p.injective (h.trans h0.symm))
  have n2 : p 2 ≠ 0 := fun h =>
    (by decide : (2 : Agent) ≠ 0) (p.injective (h.trans h0.symm))
  have p1 : p 1 = 1 ∨ p 1 = 2 := by
    generalize h : p 1 = i at n1
    fin_cases i <;> simp_all
  rcases p1 with a|a
  · have a' : p 2 ≠ 1 := fun h =>
      (by decide : (2 : Agent) ≠ 1) (p.injective (h.trans a.symm))
    have b : p 2=2 := by
      generalize h : p 2 = i at n2 a'
      fin_cases i <;> simp_all
    left
    apply Equiv.ext
    intro i; fin_cases i
    · exact h0
    · exact a
    · exact b
  · have a' : p 2 ≠ 2 := fun h =>
      (by decide : (2 : Agent) ≠ 1) (p.injective (h.trans a.symm))
    have b : p 2=1 := by
      generalize h : p 2 = i at n2 a'
      fin_cases i <;> simp_all
    right
    apply Equiv.ext
    intro i; fin_cases i
    · exact h0
    · exact a
    · exact b

theorem maximal_same_primary_reorder (v : Price) (p q : Equiv.Perm Agent)
    (same : p 0 = q 0) {b : ℝ} (m : MaximalPotential (rowPrice p v) b) :
    MaximalPotential (rowPrice q v) b := by
  let r : Equiv.Perm Agent := q.trans p.symm
  have h : r 0=0 := by
    change p.symm (q 0)=0
    rw [←same,Equiv.symm_apply_apply]
  have source : rowPrice r (rowPrice p v) = rowPrice q v := by
    funext g t
    change v (p (p.symm (q g))) t = v (q g) t
    rw [Equiv.apply_symm_apply]
  rw [←source]
  rcases row_fixed_zero_permutation r h with eq|eq
  · rw [eq]; exact m
  · rw [eq]
    obtain ⟨T,ad,ht,upper⟩ := m
    have accept (Z : Bills) : Admissible (rowPrice flip12 (rowPrice p v)) Z ↔
        Admissible (rowPrice p v) Z := by
      exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.symm⟩,
        fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.symm⟩⟩
    exact ⟨T,(accept T).mpr ad,ht,fun U uh => upper U ((accept U).mp uh)⟩

theorem attains_all_rows_relabel (v : Price) (p : Equiv.Perm Agent)
    (X : Bills) (i : Agent) (b : ℝ) :
    AttainsQuote (rowPrice p v) i (reorder X p) b ↔ AttainsQuote v (p i) X b := by
  constructor
  · rintro ⟨j,ji,g,h⟩
    refine ⟨p j,p.injective.ne ji,?_,h⟩
    exact (accepts_reorder (rowPrice p v) i X p j).mp g
  · rintro ⟨j,ji,g,h⟩
    refine ⟨p.symm j,?_,?_,?_⟩
    · intro eq
      exact ji (by rw [←eq,Equiv.apply_symm_apply])
    · apply (accepts_reorder (rowPrice p v) i X p (p.symm j)).mpr
      simpa only [Accepts,rowPrice,Equiv.apply_symm_apply] using g
    · simpa only [rowPrice,reorder,Equiv.apply_symm_apply] using h

theorem name_two_physical_rows (i j : Agent) (ij : i ≠ j) :
    ∃ r : Equiv.Perm Agent, r 0=i ∧ r 1=j := by
  have exists_last : ∃ t : Agent, t ≠ i ∧ t ≠ j := by
    fin_cases i <;> fin_cases j
    · contradiction
    · exact ⟨2,by decide,by decide⟩
    · exact ⟨1,by decide,by decide⟩
    · exact ⟨2,by decide,by decide⟩
    · contradiction
    · exact ⟨0,by decide,by decide⟩
    · exact ⟨1,by decide,by decide⟩
    · exact ⟨0,by decide,by decide⟩
    · contradiction
  obtain ⟨t,ti,tj⟩ := exists_last
  let f : Agent → Agent := ![i,j,t]
  have inj : Function.Injective f := by
    intro u v eq; fin_cases u <;> fin_cases v
    all_goals
      first
      | rfl
      | exact False.elim (ij eq)
      | exact False.elim (ij eq.symm)
      | exact False.elim (ti eq)
      | exact False.elim (ti eq.symm)
      | exact False.elim (tj eq)
      | exact False.elim (tj eq.symm)
  exact ⟨Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩,rfl,rfl⟩

theorem one_board_has_two_labels (A B : Agent → Prop) (h : ∀ i, A i ∨ B i) :
    (∃ i j, i ≠ j ∧ A i ∧ A j) ∨ (∃ i j, i ≠ j ∧ B i ∧ B j) := by
  rcases h 0 with a0 | b0 <;> rcases h 1 with a1 | b1 <;> rcases h 2 with a2 | b2
  · exact Or.inl ⟨0,1,by decide,a0,a1⟩
  · exact Or.inl ⟨0,1,by decide,a0,a1⟩
  · exact Or.inl ⟨0,2,by decide,a0,a2⟩
  · exact Or.inr ⟨1,2,by decide,b1,b2⟩
  · exact Or.inl ⟨1,2,by decide,a1,a2⟩
  · exact Or.inr ⟨0,2,by decide,b0,b2⟩
  · exact Or.inr ⟨0,1,by decide,b0,b1⟩
  · exact Or.inr ⟨0,1,by decide,b0,b1⟩

theorem relabel_two_quotes (v : Price) (X : Bills) (r : Equiv.Perm Agent)
    (b : Agent → ℝ)
    (m : ∀ i, MaximalPotential (rowPrice (Equiv.swap 0 i) v) (b i))
    (a0 : AttainsQuote v (r 0) X (b (r 0)))
    (a1 : AttainsQuote v (r 1) X (b (r 1))) :
    MaximalPotential (rowPrice r v) (b (r 0)) ∧
    MaximalPotential (rowPrice (Equiv.swap 0 1) (rowPrice r v)) (b (r 1)) ∧
    AttainsQuote (rowPrice r v) 0 (reorder X r) (b (r 0)) ∧
    AttainsQuote (rowPrice r v) 1 (reorder X r) (b (r 1)) := by
  have eq : rowPrice ((Equiv.swap 0 1).trans r) v =
     rowPrice (Equiv.swap 0 1) (rowPrice r v) := rfl
  refine ⟨maximal_same_primary_reorder v (Equiv.swap 0 (r 0)) r
    (Equiv.swap_apply_left _ _) (m (r 0)),
    eq ▸ maximal_same_primary_reorder v (Equiv.swap 0 (r 1)) ((Equiv.swap 0 1).trans r)
      (by simp) (m (r 1)), (attains_all_rows_relabel v r X 0 _).mpr a0,
    (attains_all_rows_relabel v r X 1 _).mpr a1⟩

end AllocationTheory.AllInventory
