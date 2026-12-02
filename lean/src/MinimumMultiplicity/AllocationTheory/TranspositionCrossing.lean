import MinimumMultiplicity.AllocationTheory.TranspositionDivision

namespace AllocationTheory.Transposition
open Finset AllocationTheory.AllInventory
open AllocationTheory.CrossingScalar (cash Cross Pays divideChoose)
open AllocationTheory.FloorTrim (Cut)
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

theorem crossingCut {S P Q D E : Finset G} (c : Cut univ S P Q)
    (cross : Cross S P D E) : Cut univ D E Q := by
  have cutD : D⊆S∪P := by
    intro g h; rw [←cross.full]; exact mem_union_left _ h
  have cutE : E⊆S∪P := by
    intro g h; rw [←cross.full]; exact mem_union_right _ h
  have sep : Disjoint (S∪P) Q := by
    exact disjoint_union_left.mpr ⟨c.fe,c.de⟩
  refine ⟨cross.separate,sep.mono_left cutD,sep.mono_left cutE,?_⟩
  rw [cross.full,c.full]

theorem crossingAvoids {S P Q D E : Finset G} (c : Cut univ S P Q)
    (cross : Cross S P D E) (qN : Q.Nonempty) :
    ∀ K, (K=S ∨ K=P ∨ K=Q) → ¬ K⊆D := by
  intro K choice inc
  cases choice with
  | inl ks =>
    subst K
    obtain ⟨t,ht⟩ := cross.ex
    have h := mem_inter.mp ht
    exact disjoint_left.mp cross.separate (inc h.2) h.1
  | inr prior =>
    rcases prior with kp | kq
    · subst K
      obtain ⟨t,ht⟩ := cross.ey
      have h := mem_inter.mp ht
      exact disjoint_left.mp cross.separate (inc h.2) h.1
    · subst K
      obtain ⟨t,ht⟩ := qN
      exact disjoint_left.mp (crossingCut c cross).fe (inc ht) ht

theorem full_of_three_cut {D E Q : Finset G} (c : Cut univ D E Q) :
    Full (![D,E,Q] : Bills) := by
  refine full_three D E Q c.fd c.fe c.de ?_
  intro x
  have u : x∈D∪E∪Q := by rw [c.full]; exact mem_univ x
  simpa only [mem_union,or_assoc] using u

theorem Family.rejects_dominant_exterior {v : Price} {S P Q : Finset G} (f : Family v S P Q)
    (p : Positive v) (wideS : 1<S.card) (wideP : 1<P.card)
    (refuse : ¬ Accepts v 1 ![S,P,Q] 0)
    {b : ℝ} (quote : RowPotential v 2 b) (sq : val (v 2) S≤b) (bq : b≤val (v 2) Q)
    (u : G) (up : IsLeastAtom (v 1) P u)
    (lead : ∀ g∈Q, val (v 1) (Q.erase g)≤val (v 1) (P.erase u)) :
    ¬ Accepts v 0 ![S,P,Q] 1 := by
  intro buy
  let H := val (v 1) (P.erase u)
  obtain ⟨hs,_,D,E,c,d,e⟩ := f.leading_crossing_start p wideS wideP refuse quote sq bq u up lead
  obtain ⟨a,aq⟩ := leastAtom_exists (v 0) Q f.qN
  let τ := val (v 0) (Q.erase a)
  have olda : τ≤val (v 0) S := f.first 0 2 a aq.mem
  have oldb : τ≤val (v 0) P := buy 2 a aq.mem
  have half : τ+τ≤cash (v 0) (S∪P) := by
    change τ+τ≤val (v 0) (S∪P)
    rw [val_union _ _ _ f.cut.fd]
    exact add_le_add olda oldb
  obtain ⟨U,V,hc,hu,_,cv,pp,qq⟩ := divideChoose (v 1) (v 0)
    (p 1) (fun x => (p 0 x).le) S P D E c H τ d e hs up.head_le half
  let Z : Bills := ![V,U,Q]
  have fullZ : Full Z := full_of_three_cut (crossingCut f.cut hc.swap)
  have ac0 : Accepts v 0 Z 0 := by
    intro j g hg
    fin_cases j
    · exact val_erase_le _ (fun x => (p 0 x).le) g _ hg
    · exact qq g hg
    · exact (aq.head_le g hg).trans cv
  have ac1 : Accepts v 1 Z 1 := by
    intro j g hg
    fin_cases j
    · exact pp g hg
    · exact val_erase_le _ (fun x => (p 1 x).le) g _ hg
    · exact (lead g hg).trans hu.le
  have paid : EFX v Z := by
    refine stable_receipt v p 2 quote Z fullZ ?_ bq (fun K => K=S∨K=P∨K=Q) f.onlyReceipts ?_
    · intro i hn
      fin_cases i
      · exact ac0
      · exact ac1
      · exact False.elim (hn rfl)
    · intro i hn K kin old
      fin_cases i
      · exact False.elim (crossingAvoids f.cut hc.swap f.qN K old kin)
      · exact False.elim (crossingAvoids f.cut hc f.qN K old kin)
      · exact False.elim (hn rfl)
  have ez : V=S := by
    rcases f.cover Z fullZ paid with eq|eq
    · exact congrFun eq 0
    · exact congrFun eq 0
  obtain ⟨g,hg⟩ := hc.ey
  have gg := mem_inter.mp hg
  exact disjoint_left.mp f.cut.fd (ez ▸ gg.1) gg.2

end AllocationTheory.Transposition
