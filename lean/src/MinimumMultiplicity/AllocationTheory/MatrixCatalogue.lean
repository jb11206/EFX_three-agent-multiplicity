import MinimumMultiplicity.AllocationTheory.IncidenceInterface
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace AllocationTheory.Incidence
open Finset ValuationTools.FiniteRepricing

def vec (M : A×A → Nat) : List Nat :=
  [M (0,0),M (0,1),M (0,2),M (1,0),M (1,1),M (1,2),M (2,0),M (2,1),M (2,2)]

theorem vec_injective : Function.Injective vec := by
  intro M N eq; funext ij
  rcases ij with ⟨i,j⟩
  simp only [vec,List.cons.injEq,and_true] at eq
  fin_cases i <;> fin_cases j <;> tauto

def weakComps : Nat → Nat → List (List Nat)
  | 0,n => if n=0 then [[]] else []
  | k+1,n => (List.range (n+1)).flatMap fun a =>
      (weakComps k (n-a)).map (fun xs => a::xs)

theorem mem_weakComps (xs : List Nat) : xs∈weakComps xs.length xs.sum := by
  induction xs with
  | nil => simp [weakComps]
  | cons a t ih =>
    simp only [List.length_cons,List.sum_cons,weakComps,List.mem_flatMap,
      List.mem_range,List.mem_map]
    refine ⟨a,by omega,t,?_,rfl⟩
    simpa using ih

theorem cell_total (X Y : Owner) : (vec (cells X Y)).sum = 9 := by
  classical
  have sum9 : (∑ ij,cells X Y ij)=9 := by
    let t : G → A×A := fun g=>(X g,Y g)
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv t)
    simpa only [Fintype.card_sigma,Fintype.card_fin,cells,t] using h
  simpa [vec,Fintype.sum_prod_type,Fin.sum_univ_three,Nat.add_assoc] using sum9

theorem physical_vec_mem (X Y : Owner) : vec (cells X Y)∈weakComps 9 9 := by
  have h := mem_weakComps (vec (cells X Y))
  rw [cell_total] at h
  exact h

def shaped (l : List Nat) : Bool :=
  match l with
  | [a,b,c,d,e,f,g,h,i] =>
    2≤a+b+c && 2≤d+e+f && 2≤g+h+i &&
    2≤a+d+g && 2≤b+e+h && 2≤c+f+i && a+e+i<9
  | _ => false

def nonbareCodes : List (List Nat) := (weakComps 9 9).filter shaped

private theorem cells_row (X Y : Owner) (i : A) :
    (∑ j:A,cells X Y (i,j))=(packet X i).card := by
  classical
  change _=((Finset.univ : Finset G).filter (fun g=>X g=i)).card
  let S := (Finset.univ : Finset G).filter (fun g=>X g=i)
  have f (j : A) : cells X Y (i,j)=(S.filter (fun g => Y g=j)).card := by
    rw [cells,Fintype.card_subtype]
    apply congrArg Finset.card
    ext g;simp [S,Prod.ext_iff]
  simp_rw [f]
  simpa [S] using (Finset.sum_card_fiberwise_eq_card_filter S Finset.univ Y)

private theorem cells_col (X Y : Owner) (j : A) :
    (∑ i:A,cells X Y (i,j))=(packet Y j).card := by
  have f (i : A) : cells X Y (i,j)=cells Y X (j,i) := by
    classical
    simp only [cells,Fintype.card_subtype]
    apply congrArg Finset.card
    ext g;simp [Prod.ext_iff,and_comm]
  simp_rw [f];exact cells_row Y X j

private theorem offdiag {X Y : Owner} (ne : X≠Y) :
  cells X Y (0,0)+cells X Y (1,1)+cells X Y (2,2)<9 := by
  classical
  have h : ∃ g,X g≠ Y g := by by_contra! h; exact ne (funext h)
  obtain ⟨g,gg⟩ := h
  have pos : 0<cells X Y (X g,Y g) := Fintype.card_pos_iff.mpr ⟨⟨g,rfl⟩⟩
  have tot := cell_total X Y
  simp [vec] at tot
  generalize he : X g = i at pos gg
  generalize hf : Y g = j at pos gg
  fin_cases i <;> fin_cases j
  · exact False.elim (gg rfl)
  · change 0<cells X Y (0,1) at pos; omega
  · change 0<cells X Y (0,2) at pos; omega
  · change 0<cells X Y (1,0) at pos; omega
  · exact False.elim (gg rfl)
  · change 0<cells X Y (1,2) at pos; omega
  · change 0<cells X Y (2,0) at pos; omega
  · change 0<cells X Y (2,1) at pos; omega
  · exact False.elim (gg rfl)

theorem nonbare_vec_mem {X Y : Owner} (ne : X≠Y)
    (hx : ∀ i,2≤(packet X i).card) (hy : ∀ i,2≤(packet Y i).card) :
    vec (cells X Y)∈nonbareCodes := by
  have dx (i:A) := (cells_row X Y i).trans_ge (hx i)
  have dy (i:A) := (cells_col X Y i).trans_ge (hy i)
  simp only [Fin.sum_univ_three] at dx dy
  apply List.mem_filter.mpr
  refine ⟨physical_vec_mem X Y,?_⟩
  simpa only [shaped,vec,Bool.and_eq_true,decide_eq_true_eq] using
    And.intro (And.intro (And.intro (And.intro (And.intro (And.intro
      (dx 0) (dx 1)) (dx 2)) (dy 0)) (dy 1)) (dy 2)) (offdiag ne)

end AllocationTheory.Incidence
