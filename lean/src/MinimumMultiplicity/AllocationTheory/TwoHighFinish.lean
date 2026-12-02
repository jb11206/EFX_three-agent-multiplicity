import MinimumMultiplicity.AllocationTheory.RowPotentialPermute
import MinimumMultiplicity.AllocationTheory.ShadowRigid

namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

theorem finish_two_high_receipts (v : Price) (pos : Positive v)
    (F D E : Finset G) (full : Full (![F,D,E] : Bills))
    {ba bb : ℝ} (ma : MaximalPotential v ba) (mb : RowPotential v 1 bb)
    (ha : ba<val (v 0) F) (hb : bb<val (v 1) D)
    (ce : Accepts v 2 ![F,D,E] 2)
    (ae : ∀ g∈E, val (v 0) (E.erase g)≤val (v 0) F) :
    EFX v (![F,D,E] : Bills) := by
  have cap := outsider_two_high_cap v pos ma F D E full 2 (by decide) ce
  have payD : val (v 0) D≤ba := le_of_not_gt (fun ngh => cap ⟨ha,ngh⟩)
  have nonneg (g : G) : 0≤v 0 g := (pos 0 g).le
  have aa : Accepts v 0 ![F,D,E] 0 := by
    intro j g hg
    fin_cases j
    · exact val_erase_le (v 0) nonneg _ _ hg
    · exact (val_erase_le (v 0) nonneg _ _ hg).trans (payD.trans ha.le)
    · exact ae g hg
  have outs : ∀ j≠1, Accepts v j ![F,D,E] j := by
    intro j jn
    fin_cases j
    · exact aa
    · exact False.elim (jn rfl)
    · exact ce
  exact strict_receipt v pos 1 mb ![F,D,E] full outs hb

private theorem bijective_listing (i j o : Agent)
    (ij : i≠j) (io : i≠o) (jo : j≠o) :
    Function.Bijective (![i,j,o] : Agent → Agent) := by
  apply Finite.injective_iff_bijective.mp
  intro a b h
  fin_cases a <;> fin_cases b <;> try rfl
  · exact False.elim (ij h)
  · exact False.elim (io h)
  · exact False.elim (ij h.symm)
  · exact False.elim (jo h)
  · exact False.elim (io h.symm)
  · exact False.elim (jo h.symm)

theorem finish_two_high_any_rows (v : Price) (pos : Positive v)
    (i j o : Agent) (ij : i≠j) (io : i≠o) (jo : j≠o)
    (X : Bills) (full : Full X)
    {ba bb : ℝ} (ma : RowPotential v i ba) (mb : RowPotential v j bb)
    (ha : ba<val (v i) (X i)) (hb : bb<val (v j) (X j))
    (observer : Accepts v o X o)
    (head : ∀ g∈X o, val (v i) ((X o).erase g)≤val (v i) (X i)) :
    EFX v X := by
  let r : Equiv.Perm Agent := Equiv.ofBijective ![i,j,o] (bijective_listing i j o ij io jo)
  have ri : r 0=i := rfl
  have rj : r 1=j := rfl
  have ro : r 2=o := rfl
  let w := rowPrice r v
  have wp : Positive w := fun a g => pos (r a) g
  have one : RowPotential w 0 ba := (row_potential_reprice v r 0 ba).mpr (by simpa only [ri] using ma)
  have wm : MaximalPotential w ba := by
    unfold RowPotential at one
    have eq : rowPrice (Equiv.swap 0 0) w = w := by
      funext a g
      change w (Equiv.swap 0 0 a) g=w a g
      simp
    rw [eq] at one
    exact one
  have wn : RowPotential w 1 bb := (row_potential_reprice v r 1 bb).mpr (by simpa only [rj] using mb)
  have order : (![X i,X j,X o] : Bills)=reorder X r := by
    funext a
    fin_cases a <;> rfl
  have wf : Full (![X i,X j,X o] : Bills) := by
    rw [order]; exact full_reorder X full r
  have accept : Accepts w 2 ![X i,X j,X o] 2 := by
    rw [order]
    change Accepts v (r 2) (reorder X r) 2
    exact (accepts_reorder v (r 2) X r 2).mpr (by simpa only [ro] using observer)
  have done := finish_two_high_receipts w wp (X i) (X j) (X o) wf wm wn ha hb accept head
  have inReorder : EFX w (reorder X r) := by simpa only [order] using done
  have same : reorder (reorder X r) r.symm=X := by
    funext a
    change X (r (r.symm a))=X a
    rw [r.apply_symm_apply]
  simpa only [same] using fair_back v r inReorder

end AllocationTheory.AllInventory
