import MinimumMultiplicity.AllocationTheory.MatrixCatalogue

namespace AllocationTheory.Incidence
open Finset ValuationTools.FiniteRepricing

def unvec (l : List Nat) (ij : A×A) : Nat := l[3*ij.1.val+ij.2.val]?.getD 0

private theorem unvec_vec (M : A×A → Nat) : unvec (vec M)=M := by
  funext ij;rcases ij with ⟨i,j⟩;fin_cases i <;> fin_cases j <;> rfl

def permutations : List (Equiv.Perm A) :=
  [Equiv.refl _,Equiv.swap 0 1,Equiv.swap 0 2,Equiv.swap 1 2,
   (Equiv.swap 0 1).trans (Equiv.swap 1 2),(Equiv.swap 1 2).trans (Equiv.swap 0 1)]
def ways : List (Equiv.Perm A × Bool) :=
  permutations.flatMap (fun r => [(r,false),(r,true)])
def symVec (l : List Nat) (w : Equiv.Perm A × Bool) : List Nat :=
  vec (fun ij => if w.2 then unvec l (w.1 ij.2,w.1 ij.1) else unvec l (w.1 ij.1,w.1 ij.2))
def chooseWay (l : List Nat) (u v : Equiv.Perm A × Bool) :=
  if symVec l u ≤ symVec l v then u else v
def canonicalWay (l : List Nat) : Equiv.Perm A × Bool := ways.foldl (chooseWay l) (Equiv.refl _,false)
def canonical (l : List Nat) : List Nat := symVec l (canonicalWay l)
def orbitCodes := (nonbareCodes.map canonical).eraseDups

def oriented (p : Chart) (w : Equiv.Perm A × Bool) : Chart :=
  if w.2 then (names w.1 (Equiv.refl _) p.2,names w.1 (Equiv.refl _) p.1)
  else (names w.1 (Equiv.refl _) p.1,names w.1 (Equiv.refl _) p.2)

private theorem sym_counts (p : Chart) (r : Equiv.Perm A) (f : Bool) :
  vec (cells (oriented p (r,f)).1 (oriented p (r,f)).2)=symVec (vec (cells p.1 p.2)) (r,f) := by
  rcases p with ⟨X,Y⟩
  apply congrArg vec;funext ij;rcases ij with ⟨i,j⟩
  cases f <;>
    simp only [oriented,Bool.false_eq_true,ite_false,ite_true,unvec_vec,cells,
      Fintype.card_subtype] <;> apply congrArg Finset.card <;> ext g <;>
    simp [names,Prod.ext_iff,Equiv.symm_apply_eq,and_comm]

private theorem chart_paid_of_oriented {X Y : Owner} (w : Equiv.Perm A × Bool)
    (p : Paid (oriented (X,Y) w)) : Paid (X,Y) := by
  rintro v hp hg hX hY
  obtain ⟨r,f⟩:=w
  have pos : Positive (rowPrice r (Equiv.refl _) v) := fun i g => hp (r i) g
  have gen := generic_names r (Equiv.refl _) hg
  rw [←count_names r (Equiv.refl _) v]
  cases f
  · exact p _ pos gen (fair_names _ _ hX) (fair_names _ _ hY)
  · exact p _ pos gen (fair_names _ _ hY) (fair_names _ _ hX)

def CodePaid (l : List Nat) : Prop := ∃ w : Chart,vec (cells w.1 w.2)=l ∧ Paid w

private theorem paid_eq_matrix {p q : Chart} (eq : cells p.1 p.2=cells q.1 q.2)
    (pay : Paid p) : Paid q := by
  rintro v hp hg fp fq
  obtain ⟨s,a,b⟩ := match_cells p.1 p.2 q.1 q.2 (Equiv.refl _) (fun ij => congrFun eq ij)
  rw [←count_names (Equiv.refl _) s v]
  exact pay _ (fun i j=>hp _ _) (generic_names _ _ hg) (a ▸ fair_names _ s fp) (b ▸ fair_names _ s fq)

private theorem paid_of_symVec {p : Chart} (w : Equiv.Perm A × Bool)
    (h : CodePaid (symVec (vec (cells p.1 p.2)) w)) : Paid p := by
  obtain ⟨q,hq,pay⟩ := h
  have eq := hq.trans (sym_counts p w.1 w.2).symm
  exact chart_paid_of_oriented w (paid_eq_matrix (vec_injective eq) pay)

theorem paid_of_canonical {X Y : Owner}
    (h : CodePaid (canonical (vec (cells X Y)))) : Paid (X,Y) :=
  paid_of_symVec (p:=(X,Y)) (canonicalWay (vec (cells X Y))) h

private theorem packet_pos {X : Owner} (h : Function.Surjective X) (i : A) :
    0<(packet X i).card := by
  obtain ⟨g,gg⟩:=h i
  exact Finset.card_pos.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,gg⟩⟩

theorem exact_nine_of_numeric_catalogue
    (singleton : ∀ X Y : Owner, X≠Y → (∃ i,(packet X i).card=1) → Paid (X,Y))
    (repo : ∀ l∈orbitCodes, CodePaid l) : IsLeast (allCounts A G) 3 := by
  let C : Set Chart := {w | w.1≠w.2 ∧ Function.Surjective w.1 ∧ Function.Surjective w.2}
  apply exact_nine_of_paid_cover (C:=C)
  · intro X Y xy sx sy
    exact ⟨(X,Y),⟨xy,sx,sy⟩,Or.inl ⟨Equiv.refl _,fun _=>rfl⟩⟩
  · rintro ⟨X,Y⟩ ⟨xy,hx,hy⟩
    by_cases bx : ∃ i,(packet X i).card=1
    · exact singleton X Y xy bx
    by_cases byy : ∃ i,(packet Y i).card=1
    · exact fun v p g f k => singleton Y X xy.symm byy v p g k f
    change X≠Y at xy
    change Function.Surjective X at hx
    change Function.Surjective Y at hy
    push Not at bx byy
    have H (i : A) : 2≤(packet X i).card := by have hpos : 0<(packet X i).card := packet_pos hx i;have hne := bx i;omega
    have K (i : A) : 2≤(packet Y i).card := by have hpos : 0<(packet Y i).card := packet_pos hy i;have hne := byy i;omega
    apply paid_of_canonical
    apply repo
    exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_,nonbare_vec_mem xy H K,rfl⟩)

end AllocationTheory.Incidence
