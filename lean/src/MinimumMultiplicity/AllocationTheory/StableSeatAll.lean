import MinimumMultiplicity.AllocationTheory.StableSeat

namespace AllocationTheory.AllInventory
open Finset
open AllocationTheory.CrossingScalar (Pays)
open AllocationTheory.FloorTrim (Cut)
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

def RowPotential (v : Price) (i : Agent) (b : ℝ) : Prop :=
  MaximalPotential (rowPrice (Equiv.swap 0 i) v) b

private theorem known_reprice (v : Price) (r : Equiv.Perm Agent) (Listed : Finset G → Prop)
    (known : OnlyReceipts v Listed) : OnlyReceipts (rowPrice r v) Listed := by
  intro X fx fair j
  have old := known (reorder X r.symm) (full_reorder X fx r.symm) (fair_back v r fair) (r j)
  simpa [reorder] using old

theorem row_rival_at_exact_floor (v : Price) (p : Positive v) (i : Agent) {b : ℝ}
    (max : RowPotential v i b) (F D E : Finset G) (c : Cut univ F D E)
    (ef : val (v i) F=b) (j : Agent) (ji : j≠i)
    (jf : Pays (v j) E F) (jd : Pays (v j) E D)
    (Listed : Finset G → Prop) (known : OnlyReceipts v Listed)
    (exclude : ∀ K : Finset G, K⊆D → Listed K → val (v i) K≤b) :
    val (v i) D≤b := by
  let r : Equiv.Perm Agent := Equiv.swap 0 i
  have ri : r 0=i := Equiv.swap_apply_left ..
  let w := rowPrice r v
  have wp : Positive w := fun j g => p (r j) g
  have q : MaximalPotential w b := max
  have j0 : r.symm j≠0 := by
    intro h
    apply ji
    rw [←ri, ←h, Equiv.apply_symm_apply]
  have e0 : val (w 0) F=b := by simpa [w,rowPrice,ri] using ef
  have j1 : Pays (w (r.symm j)) E F := by simpa [w,rowPrice] using jf
  have j2 : Pays (w (r.symm j)) E D := by simpa [w,rowPrice] using jd
  have bound : ∀ K : Finset G, K⊆D → Listed K → val (w 0) K≤b := by
    intro K kd l; simpa [w,rowPrice,ri] using exclude K kd l
  have he := paid_rival_at_exact_floor w wp q F D E c e0 (r.symm j) j0 j1 j2 Listed
    (known_reprice v r Listed known) bound
  simpa [w,rowPrice,ri] using he

private theorem trip_cut {X : Bills} (h : Full X) : Cut univ (X 0) (X 1) (X 2) := by
  refine ⟨full_disjoint X h (by decide),full_disjoint X h (by decide),
    full_disjoint X h (by decide),?_⟩
  ext x
  simp only [mem_union,mem_univ,iff_true]
  obtain ⟨j,hj,_⟩ := h.2 x (mem_univ x)
  fin_cases j
  · exact Or.inl (Or.inl hj)
  · exact Or.inl (Or.inr hj)
  · exact Or.inr hj

private theorem normalized_support (v : Price) (p : Positive v) {b : ℝ}
    (max : MaximalPotential v b) (X : Bills) (fx : Full X)
    (h1 : Accepts v 1 X 1) (h2 : Accepts v 2 X 2)
    (receipt : b≤val (v 0) (X 0)) (Listed : Finset G → Prop) (known : OnlyReceipts v Listed)
    (ex : ∀ j ≠ 0, ∀ K : Finset G, K⊆X j → Listed K → val (v 0) K≤b) :
    EFX v X := by
  have xrepr : (![X 0,X 1,X 2] : Bills)=X := by
    funext i
    fin_cases i <;> rfl
  simpa only [xrepr] using
    stable_seat_with_catalogue v p max (X 0) (X 1) (X 2)
      (trip_cut fx) receipt (by simpa only [xrepr] using h1) (by simpa only [xrepr] using h2)
      Listed known (ex 1 (by decide)) (ex 2 (by decide))

theorem stable_receipt (v : Price) (p : Positive v) (i : Agent) {b : ℝ}
    (max : RowPotential v i b) (X : Bills) (fx : Full X)
    (other : ∀ j≠i, Accepts v j X j) (receipt : b≤val (v i) (X i))
    (Listed : Finset G → Prop) (known : OnlyReceipts v Listed)
    (ex : ∀ j≠i, ∀ K : Finset G, K⊆X j → Listed K → val (v i) K≤b) :
    EFX v X := by
  let r : Equiv.Perm Agent := Equiv.swap 0 i
  have ri : r 0=i := Equiv.swap_apply_left ..
  let w := rowPrice r v
  let Z := reorder X r
  have wp : Positive w := fun j g => p (r j) g
  have zf : Full Z := full_reorder X fx r
  have q : MaximalPotential w b := max
  have ne (j : Agent) (j0 : j≠0) : r j≠i :=
    fun je => j0 (r.injective (je.trans ri.symm))
  have out (j : Agent) (j0 : j≠0) : Accepts w j Z j := by
    change Accepts v (r j) (reorder X r) j
    exact (accepts_reorder v (r j) X r j).mpr (other (r j) (ne j j0))
  have fl : b≤val (w 0) (Z 0) := by simpa [w,Z,rowPrice,reorder,ri] using receipt
  have zz : ∀ j≠0, ∀ K : Finset G, K⊆Z j → Listed K → val (w 0) K≤b := by
    intro j j0 K ks l
    have h := ex (r j) (ne j j0) K ks l
    simpa [w,rowPrice,ri] using h
  have fair := normalized_support w wp q Z zf (out 1 (by decide)) (out 2 (by decide))
    fl Listed (known_reprice v r Listed known) zz
  have back : reorder Z r.symm=X := by
    funext j
    change X (r (r.symm j))=X j
    rw [Equiv.apply_symm_apply]
  simpa only [back] using fair_back v r fair

theorem strict_receipt (v : Price) (p : Positive v) (i : Agent) {b : ℝ}
    (max : RowPotential v i b) (X : Bills) (fx : Full X)
    (other : ∀ j≠i, Accepts v j X j) (receipt : b<val (v i) (X i)) :
    EFX v X := by
  let r : Equiv.Perm Agent := Equiv.swap 0 i
  have ri : r 0=i := Equiv.swap_apply_left ..
  let w := rowPrice r v
  let Z := reorder X r
  have wp : Positive w := fun j g => p (r j) g
  have zf : Full Z := full_reorder X fx r
  have q : MaximalPotential w b := max
  have ne (j : Agent) (j0 : j≠0) : r j≠i :=
    fun je => j0 (r.injective (je.trans ri.symm))
  have out (j : Agent) (j0 : j≠0) : Accepts w j Z j := by
    change Accepts v (r j) (reorder X r) j
    exact (accepts_reorder v (r j) X r j).mpr (other (r j) (ne j j0))
  have fl : b<val (w 0) (Z 0) := by simpa [w,Z,rowPrice,reorder,ri] using receipt
  have zrepr : (![Z 0,Z 1,Z 2] : Bills)=Z := by
    funext j
    fin_cases j <;> rfl
  have fair : EFX w Z := by
    simpa only [zrepr] using
      strict_stable_seat w wp q (Z 0) (Z 1) (Z 2) (trip_cut zf) fl
        (by simpa only [zrepr] using out 1 (by decide))
        (by simpa only [zrepr] using out 2 (by decide))
  have back : reorder Z r.symm=X := by
    funext j
    change X (r (r.symm j))=X j
    rw [Equiv.apply_symm_apply]
  simpa only [back] using fair_back v r fair

end AllocationTheory.AllInventory
