import MinimumMultiplicity.AllocationTheory.TranspositionRoster
import MinimumMultiplicity.AllocationTheory.RowPotentialTools

namespace AllocationTheory.Transposition
open Finset AllocationTheory.AllInventory
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

private theorem full1 {v : Price} {S P Q : Finset G} (f : Family v S P Q) :
    Full (![S,P,Q] : Bills) := by
  refine full_three S P Q f.cut.fd f.cut.fe f.cut.de ?_
  intro g
  have m : g∈S∪P∪Q := by simp [f.cut.full]
  simp only [mem_union] at m
  rcases m with (s|p) | q
  · exact Or.inl s
  · exact Or.inr (Or.inl p)
  · exact Or.inr (Or.inr q)

private noncomputable def sw : Equiv.Perm Agent := Equiv.ofBijective ![0,2,1] (by decide)
private theorem swapped (S P Q : Finset G) : reorder (![S,P,Q]:Bills) sw=![S,Q,P] := by
  funext j;fin_cases j <;> rfl

private theorem noFixed {v : Price} {S P Q : Finset G} (f : Family v S P Q)
    (i : Agent) (i0 : i≠0) : ¬ PairAt v i := by
  have pnq : P≠Q := by
    intro e
    obtain ⟨x,px⟩ := f.pN
    exact disjoint_left.mp f.cut.de px (e ▸ px)
  rintro ⟨X,Y,xf,xe,yf,ye,eq,ne⟩
  rcases f.cover X xf xe with hX | hX <;> rcases f.cover Y yf ye with hY | hY
  · exact ne (hX.trans hY.symm)
  · rw [hX,hY] at eq
    fin_cases i
    · exact i0 rfl
    · exact pnq eq
    · exact pnq eq.symm
  · rw [hX,hY] at eq
    fin_cases i
    · exact i0 rfl
    · exact pnq eq.symm
    · exact pnq eq
  · exact ne (hX.trans hY.symm)

theorem Family.mover_quotes {v : Price} {S P Q : Finset G} (f : Family v S P Q)
    (p : Positive v) (gen : ∀ i, DistinctRow (v i))
    (alt : Accepts v 0 ![S,P,Q] 1 ∨ Accepts v 0 ![S,P,Q] 2) :
    ∀ i≠0, RowPotential v i (min (val (v i) P) (val (v i) Q)) := by
  have ⟨nr1,nr2⟩ := f.movers_refuse_spectator alt
  have ⟨mo1,mo2⟩ := f.movers_cross_accept
  intro i i0
  obtain ⟨b, max, X, fx, ex, j, ji, ac, hi, hj⟩ :=
    row_maximum_has_alternate_of_no_pair v p gen i (noFixed f i i0)
  have upper : b≤min (val (v i) P) (val (v i) Q) := by
    rcases f.cover X fx ex with e | e
    · rw [e] at ac hi hj
      fin_cases i <;> fin_cases j
      all_goals first
        | exact False.elim (i0 rfl)
        | exact False.elim (ji rfl)
        | exact False.elim (nr1 ac)
        | exact False.elim (nr2 ac)
        | exact le_min hi hj
        | exact le_min hj hi
    · rw [e] at ac hi hj
      have j0 : j≠0 := by
        intro jz; subst j
        have old : Accepts v i ![S,P,Q] 0 :=
          (accepts_reorder v i (![S,P,Q] : Bills) sw 0).mp
            (by simpa only [swapped] using ac)
        fin_cases i
        · exact i0 rfl
        · exact nr1 old
        · exact nr2 old
      fin_cases i <;> fin_cases j
      all_goals first
        | exact False.elim (i0 rfl)
        | exact False.elim (ji rfl)
        | exact False.elim (j0 rfl)
        | exact le_min hi hj
        | exact le_min hj hi
  have lower : min (val (v i) P) (val (v i) Q)≤b := by
    fin_cases i
    · exact False.elim (i0 rfl)
    · exact row_potential_ge_acceptable_pair v 1 max _ (full1 f) f.first 2 (by decide) mo1
    · have q := row_potential_ge_acceptable_pair v 2 max _ (full1 f) f.first 1 (by decide) mo2
      simpa [min_comm] using q
  have e := le_antisymm upper lower
  rw [e] at max
  exact max

theorem Family.spectator_offer {v : Price} {S P Q : Finset G} {b : ℝ} (f : Family v S P Q)
    (entry : ∃ X : Bills, Full X ∧ EFX v X ∧ FloorAlternate v 0 X b) :
    (Accepts v 0 ![S,P,Q] 1 ∨ Accepts v 0 ![S,P,Q] 2) ∧
      b≤val (v 0) S ∧ b≤max (val (v 0) P) (val (v 0) Q) := by
  obtain ⟨X,fx,ex,j,j0,ac,hi,hj⟩ := entry
  rcases f.cover X fx ex with h | h
  · rw [h] at ac hi hj
    refine ⟨?_,hi,?_⟩
    · fin_cases j
      · exact False.elim (j0 rfl)
      · exact Or.inl ac
      · exact Or.inr ac
    · fin_cases j
      · exact False.elim (j0 rfl)
      · exact hj.trans (le_max_left _ _)
      · exact hj.trans (le_max_right _ _)
  · rw [h] at ac hi hj
    have old : Accepts v 0 ![S,P,Q] (sw j) :=
      (accepts_reorder v 0 (![S,P,Q]:Bills) sw j).mp
        (by simpa only [swapped] using ac)
    refine ⟨?_,hi,?_⟩
    · fin_cases j
      · exact False.elim (j0 rfl)
      · exact Or.inr old
      · exact Or.inl old
    · fin_cases j
      · exact False.elim (j0 rfl)
      · exact hj.trans (le_max_right _ _)
      · exact hj.trans (le_max_left _ _)

end AllocationTheory.Transposition
