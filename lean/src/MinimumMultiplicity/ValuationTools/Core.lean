import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Std.Tactic.BVDecide

namespace ValuationTools
abbrev Row := Fin 3
abbrev Good := Fin 7
abbrev Profile := Row → Good → ℝ
abbrev Allocation := Good → Row
def Nonnegative (v : Profile) : Prop := ∀ i g, 0 ≤ v i g
def favourite (v : Profile) (i : Row) (h : Good) : Prop := ∀ g, v i g ≤ v i h
def receipt (X : Allocation) (j : Row) : Finset Good := Finset.univ.filter (fun g => X g = j)
def value (v : Profile) (i : Row) (S : Finset Good) := ∑ g ∈ S, v i g
def EFX (v : Profile) (X : Allocation) : Prop :=
  ∀ i j : Row, i ≠ j → ∀ g ∈ receipt X j, value v i ((receipt X j).erase g) ≤ value v i (receipt X i)
def Three (v : Profile) : Prop := ∃ X Y Z : Allocation, X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧ EFX v X ∧ EFX v Y ∧ EFX v Z
theorem twoCover {v : Profile} (h : ¬ Three v) : ∃ X Y : Allocation, ∀ Z, EFX v Z → Z = X ∨ Z = Y := by
  classical
  by_cases p : ∃ X, EFX v X
  · obtain ⟨X,hX⟩ := p
    by_cases q : ∃ Y, EFX v Y ∧ X ≠ Y
    · obtain ⟨Y,hY,n⟩ := q
      refine ⟨X,Y,fun Z hZ => ?_⟩
      by_contra! nn
      exact h ⟨X,Y,Z,n,Ne.symm nn.1,Ne.symm nn.2,hX,hY,hZ⟩
    · exact ⟨X,X,fun Z hZ => Or.inl (by by_contra n; exact q ⟨Z,hZ,Ne.symm n⟩)⟩
  · exact ⟨fun _ => 0,fun _ => 0,fun Z hZ => (p ⟨Z,hZ⟩).elim⟩

def tag (X : Allocation) : BitVec 12 := BitVec.ofNat 12
  ((X 0).val + 3*(X 1).val + 9*(X 2).val + 27*(X 3).val + 81*(X 4).val + 243*(X 5).val + 729*(X 6).val)

def rowTest (v : Profile) (X : Allocation) (i j : Row) (g : Good) : Prop :=
  if X g = j ∧ i ≠ j then value v i ((receipt X j).erase g) ≤ value v i (receipt X i) else True
theorem efx_of_rows {v X} (h : ∀ i j g, rowTest v X i j g) : EFX v X := by
  intro i j ne g hg
  have mm : X g = j := (Finset.mem_filter.mp hg).2
  simpa [rowTest, mm, ne] using h i j g

def listGood : List Good := [0,1,2,3,4,5,6]
def listRow : List Row := [0,1,2]
theorem row_mem (i : Row) : i ∈ listRow := by fin_cases i <;> decide
theorem good_mem (i : Good) : i ∈ listGood := by fin_cases i <;> decide
def tests (X : Allocation) : List (Row × Row × Good) :=
  (listRow.flatMap fun i => listRow.flatMap fun j =>
    (listGood.filter fun g => X g == j && i != j).map fun g => (i,j,g))
theorem efx_of_tests {v X} (h : ∀ t ∈ tests X,
  value v t.1 ((receipt X t.2.1).erase t.2.2) ≤ value v t.1 (receipt X t.1)) : EFX v X := by
  intro i j ne g hg
  apply h (i,j,g)
  have mm : X g = j := (Finset.mem_filter.mp hg).2
  simp only [tests,List.mem_flatMap]
  refine ⟨i,row_mem _,j,row_mem _,?_⟩
  apply List.mem_map.mpr
  exact ⟨g, List.mem_filter.mpr ⟨good_mem _,by simp [mm,ne]⟩,rfl⟩
end ValuationTools
