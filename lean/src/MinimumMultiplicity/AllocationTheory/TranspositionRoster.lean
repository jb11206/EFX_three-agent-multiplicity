import MinimumMultiplicity.AllocationTheory.StableSeatAll

namespace AllocationTheory.Transposition
open Finset
open AllocationTheory.AllInventory
open AllocationTheory.CrossingScalar (Pays)
open AllocationTheory.FloorTrim (Cut)
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

structure Family (v : Price) (S P Q : Finset G) : Prop where
  cut : Cut univ S P Q
  sN : S.Nonempty
  pN : P.Nonempty
  qN : Q.Nonempty
  first : EFX v (![S,P,Q] : Bills)
  second : EFX v (![S,Q,P] : Bills)
  cover : ∀ Z : Bills, Full Z → EFX v Z → Z=![S,P,Q] ∨ Z=![S,Q,P]

private theorem full_first {v : Price} {S P Q : Finset G} (f : Family v S P Q) :
    Full (![S,P,Q] : Bills) := by
  refine full_three S P Q f.cut.fd f.cut.fe f.cut.de ?_
  intro g
  have h : g∈S∪P∪Q := by simp [f.cut.full]
  rcases mem_union.mp h with h | q
  · rcases mem_union.mp h with s | p
    · exact Or.inl s
    · exact Or.inr (Or.inl p)
  · exact Or.inr (Or.inr q)

private theorem distinctSP {v : Price} {S P Q : Finset G} (f : Family v S P Q) : P≠S := by
  intro p
  obtain ⟨g,gp⟩ := f.pN
  exact disjoint_left.mp f.cut.fd (p ▸ gp) gp

private theorem distinctSQ {v : Price} {S P Q : Finset G} (f : Family v S P Q) : Q≠S := by
  intro q
  obtain ⟨g,gq⟩ := f.qN
  exact disjoint_left.mp f.cut.fe (q ▸ gq) gq

theorem Family.onlyReceipts {v : Price} {S P Q : Finset G} (f : Family v S P Q) :
    OnlyReceipts v (fun K => K=S ∨ K=P ∨ K=Q) := by
  intro Z zf ze j
  rcases f.cover Z zf ze with h | h <;> rw [h]
  · fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)

private theorem A_stays {v : Price} {S P Q : Finset G} (f : Family v S P Q)
    (Z : Bills) (zf : Full Z) (ze : EFX v Z) : Z 0=S := by
  rcases f.cover Z zf ze with h | h <;> rw [h] <;> rfl

theorem Family.movers_cross_accept {v : Price} {S P Q : Finset G} (f : Family v S P Q) :
    Accepts v 1 ![S,P,Q] 2 ∧ Accepts v 2 ![S,P,Q] 1 := by
  let r : Equiv.Perm Agent := Equiv.ofBijective ![0,2,1] (by decide)
  have h : reorder (![S,P,Q] : Bills) r=![S,Q,P] := by
    funext j; fin_cases j <;> rfl
  have b : Accepts v 1 (reorder (![S,P,Q] : Bills) r) 1 := by rw [h]; exact f.second 1
  have c : Accepts v 2 (reorder (![S,P,Q] : Bills) r) 2 := by rw [h]; exact f.second 2
  exact ⟨(accepts_reorder v 1 _ r 1).mp b,(accepts_reorder v 2 _ r 2).mp c⟩

theorem Family.movers_refuse_spectator {v : Price} {S P Q : Finset G}
    (f : Family v S P Q)
    (alt : Accepts v 0 ![S,P,Q] 1 ∨ Accepts v 0 ![S,P,Q] 2) :
    ¬ Accepts v 1 ![S,P,Q] 0 ∧ ¬ Accepts v 2 ![S,P,Q] 0 := by
  have ⟨ba,ca⟩ := f.movers_cross_accept
  have ff := full_first f
  have forbidden (r : Equiv.Perm Agent)
      (act : ∀ j, Accepts v j ![S,P,Q] (r j)) (mov : ((![S,P,Q] : Bills) (r 0))≠S) :
      False := by
    have zf := full_reorder (![S,P,Q] : Bills) ff r
    have ze := fair_reordered v (![S,P,Q] : Bills) r act
    exact mov (A_stays f _ zf ze)
  constructor
  · intro acc
    rcases alt with a | a
    · apply forbidden (Equiv.ofBijective ![1,0,2] (by decide)) _ (distinctSP f)
      intro i; fin_cases i
      · exact a
      · exact acc
      · exact f.first 2
    · apply forbidden (Equiv.ofBijective ![2,0,1] (by decide)) _ (distinctSQ f)
      intro i; fin_cases i
      · exact a
      · exact acc
      · exact ca
  · intro acc
    rcases alt with a | a
    · apply forbidden (Equiv.ofBijective ![1,2,0] (by decide)) _ (distinctSP f)
      intro i; fin_cases i
      · exact a
      · exact ba
      · exact acc
    · apply forbidden (Equiv.ofBijective ![2,1,0] (by decide)) _ (distinctSQ f)
      intro i; fin_cases i
      · exact a
      · exact f.first 1
      · exact acc

end AllocationTheory.Transposition
