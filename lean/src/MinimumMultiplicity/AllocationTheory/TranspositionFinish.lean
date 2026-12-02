import MinimumMultiplicity.AllocationTheory.TranspositionCrossing

namespace AllocationTheory.Transposition
open Finset AllocationTheory.AllInventory
open AllocationTheory.CrossingScalar (cash Cross Pays divideChoose)
open AllocationTheory.FloorTrim (Cut)
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

private theorem cutRoll {F D E : Finset G} (c : Cut univ D E F) : Cut univ F D E := by
  refine ⟨c.fe.symm,c.de.symm,c.fd,?_⟩
  simpa [union_assoc,union_left_comm,union_comm] using c.full

theorem Family.stable_exterior_finishes {v : Price} {S P Q : Finset G} (f : Family v S P Q)
    (p : Positive v) {b : ℝ} (quote : RowPotential v 0 b) (bq : b≤val (v 0) Q)
    (D E : Finset G) (xr : Cross S P D E)
    (H T : ℝ) (d : H<val (v 1) D) (e : H<val (v 1) E)
    (sH : ∀ g∈S, val (v 1) (S.erase g)≤H)
    (pH : ∀ g∈P, val (v 1) (P.erase g)≤H)
    (qH : ∀ g∈Q, val (v 1) (Q.erase g)≤H)
    (qT : ∀ g∈Q, val (v 2) (Q.erase g)≤T)
    (mean : T+T≤val (v 2) (S∪P)) :
    False := by
  obtain ⟨U,V,uv,hu,_,hv,pp,qq⟩ :=
    divideChoose (v 1) (v 2) (p 1) (fun g => (p 2 g).le) S P D E xr H T d e sH pH mean
  let Z : Bills := ![Q,U,V]
  have zf : Full Z := full_of_three_cut (cutRoll (crossingCut f.cut uv))
  have ac1 : Accepts v 1 Z 1 := by
    intro i g hg
    fin_cases i
    · exact (qH g hg).trans hu.le
    · exact val_erase_le _ (fun t => (p 1 t).le) g _ hg
    · exact pp g hg
  have ac2 : Accepts v 2 Z 2 := by
    intro i g hg
    fin_cases i
    · exact (qT g hg).trans hv
    · exact qq g hg
    · exact val_erase_le _ (fun t => (p 2 t).le) g _ hg
  have fair : EFX v Z := by
    refine stable_receipt v p 0 quote Z zf ?_ bq (fun K => K=S∨K=P∨K=Q) f.onlyReceipts ?_
    · intro i ine
      fin_cases i
      · exact False.elim (ine rfl)
      · exact ac1
      · exact ac2
    · intro i ine K kin old
      fin_cases i
      · exact False.elim (ine rfl)
      · exact False.elim (crossingAvoids f.cut uv f.qN K old kin)
      · exact False.elim (crossingAvoids f.cut uv.swap f.qN K old kin)
  have qs : Q=S := by
    rcases f.cover Z zf fair with same|same
    · exact congrFun same 0
    · exact congrFun same 0
  obtain ⟨g,hg⟩ := f.qN
  exact disjoint_left.mp f.cut.fe (qs ▸ hg) hg

end AllocationTheory.Transposition
