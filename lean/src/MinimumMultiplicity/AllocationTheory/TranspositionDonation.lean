import MinimumMultiplicity.AllocationTheory.TranspositionRoster

namespace AllocationTheory.Transposition
open Finset AllocationTheory.AllInventory
open AllocationTheory.CrossingScalar (Pays)
open AllocationTheory.FloorTrim (Cut)
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

private theorem permCut {F D E : Finset G} (c : Cut univ F D E) : Cut univ E F D := by
  refine ⟨c.fe.symm,c.de.symm,c.fd,?_⟩
  simpa [union_assoc,union_left_comm,union_comm] using c.full

private theorem donationCut {S P Q : Finset G} (c : Cut univ S P Q)
    {g : G} (gp : g∈P) : Cut univ (insert g S) (P.erase g) Q := by
  refine ⟨?_,?_,c.de.mono_left (erase_subset ..),?_⟩
  · apply disjoint_left.mpr
    intro x xS xP
    rcases mem_insert.mp xS with rfl | xS
    · exact (ne_of_mem_erase xP) rfl
    · exact disjoint_left.mp c.fd xS (mem_of_mem_erase xP)
  · apply disjoint_left.mpr
    intro x xS xQ
    rcases mem_insert.mp xS with rfl | xS
    · exact disjoint_left.mp c.de gp xQ
    · exact disjoint_left.mp c.fe xS xQ
  · rw [←c.full]
    ext x
    by_cases eq : x=g
    · subst x
      simp [gp]
    · simp [eq]

private theorem fullCut {F D E : Finset G} (c : Cut univ F D E) :
    Full (![F,D,E] : Bills) := by
  refine full_three F D E c.fd c.fe c.de ?_
  intro x
  have hx : x∈F∪D∪E := by rw [c.full]; exact mem_univ x
  simpa only [mem_union,or_assoc] using hx

private theorem accept_spectator_grows {v : Price} (p : Positive v) {S P Q : Finset G}
    (old : EFX v (![S,P,Q] : Bills)) (g : G) :
    Accepts v 0 ![insert g S,P.erase g,Q] 0 := by
  intro i x hx
  have sg : val (v 0) S≤val (v 0) (insert g S) :=
    val_mono _ (fun z => (p 0 z).le) (subset_insert g S)
  fin_cases i
  · exact val_erase_le _ (fun z => (p 0 z).le) x _ hx
  · have xp : x∈P := mem_of_mem_erase hx
    apply le_trans (val_mono _ (fun z => (p 0 z).le) (erase_subset_erase x (erase_subset g P)))
    exact (old 0 1 x xp).trans sg
  · exact (old 0 2 x hx).trans sg

theorem Family.donor_refuses {v : Price} {S P Q : Finset G} (f : Family v S P Q)
    (p : Positive v) {b : ℝ} (quote : RowPotential v 2 b)
    (sq : val (v 2) S≤b) (bq : b≤val (v 2) Q)
    (g : G) (gp : g∈P) (res : (P.erase g).Nonempty) :
    ¬ Accepts v 1 ![insert g S,P.erase g,Q] 1 := by
  intro donor
  let Z : Bills := ![insert g S,P.erase g,Q]
  have d := donationCut f.cut gp
  have ff : Full Z := fullCut d
  have grow := accept_spectator_grows p f.first g
  have oldS : ∀ W : Bills, Full W → EFX v W → W 0=S := by
    intro W wf we
    rcases f.cover W wf we with hh | hh <;> rw [hh] <;> rfl
  have newS : Z 0≠S := by
    intro e
    exact disjoint_left.mp f.cut.fd (e ▸ (mem_insert_self g S)) gp
  apply newS
  apply oldS Z ff
  rcases eq_or_lt_of_le bq with eq | more
  · have noP : ¬ P⊆insert g S := by
      intro sub
      obtain ⟨j,hj⟩ := res
      rcases mem_insert.mp (sub (mem_of_mem_erase hj)) with je | js
      · exact (ne_of_mem_erase hj) je
      · exact disjoint_left.mp f.cut.fd js (mem_of_mem_erase hj)
    have noQ : ¬ Q⊆insert g S := by
      intro sub
      obtain ⟨j,jq⟩ := f.qN
      rcases mem_insert.mp (sub jq) with je | js
      · exact disjoint_left.mp f.cut.de gp (je ▸ jq)
      · exact disjoint_left.mp f.cut.fe js jq
    have qm : val (v 2) (insert g S)≤b := by
      apply row_rival_at_exact_floor v p 2 quote Q (insert g S) (P.erase g) (permCut d)
        eq.symm 1 (by decide) (donor 2) (donor 0) (fun K => K=S ∨ K=P ∨ K=Q)
        f.onlyReceipts
      intro K kd kn
      rcases kn with sk | pk | qk
      · simpa only [sk] using sq
      · exact False.elim (noP (pk ▸ kd))
      · exact False.elim (noQ (qk ▸ kd))
    have stable : Accepts v 2 Z 2 := by
      intro i x hx
      fin_cases i
      · exact (val_erase_le _ (fun t => (p 2 t).le) x _ hx).trans (qm.trans bq)
      · apply le_trans (val_mono _ (fun t => (p 2 t).le) (erase_subset_erase x (erase_subset g P)))
        exact f.first 2 1 x (mem_of_mem_erase hx)
      · exact val_erase_le _ (fun t => (p 2 t).le) x _ hx
    intro i
    fin_cases i
    · exact grow
    · exact donor
    · exact stable
  · apply strict_receipt v p 2 quote Z ff _ more
    intro i io
    fin_cases i
    · exact grow
    · exact donor
    · exact False.elim (io rfl)

end AllocationTheory.Transposition
