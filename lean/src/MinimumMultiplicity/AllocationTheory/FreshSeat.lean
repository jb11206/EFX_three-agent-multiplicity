import MinimumMultiplicity.AllocationTheory.PotentialRestriction
import MinimumMultiplicity.AllocationTheory.TwoRowCompletion

namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "Gg" => Fin (k+3)
local notation "Pay" => Agent → Gg → ℝ
local notation "Stock" => Agent → Finset Gg

private theorem full_swap01 (P Q E : Finset Gg) (f : Full (![P,Q,E] : Stock)) :
    Full (![Q,P,E] : Stock) := by
  let s : Equiv.Perm Agent := Equiv.swap 0 1
  have eq : reorder (![P,Q,E] : Stock) s = ![Q,P,E] := by
    funext i; fin_cases i <;> simp [s,reorder,Equiv.swap_apply_def]
  rw [←eq];exact full_reorder _ f s

theorem strict_potential_cap (v : Pay) (hp : Positive v) {b : ℝ}
    (M : MaximalPotential v b) (P Q E : Finset Gg)
    (f : Full (![P,Q,E] : Stock)) (i : Agent) (io : i=1 ∨ i=2)
    (ac : Accepts v i ![P,Q,E] 2) :
    val (v 0) P ≤ b ∨ val (v 0) Q ≤ b := by
  by_contra! no
  obtain ⟨_,_,_,maximal⟩ := M
  have shut : ¬∃ Y, Admissible v Y ∧ b<potential v Y := by
    rintro ⟨Y,fy,up⟩; exact (not_lt_of_ge (maximal Y fy)) up
  rcases lt_trichotomy (val (v 0) P) (val (v 0) Q) with lt|eq|gt
  · have sw : Accepts v i ![Q,P,E] 2 := by
      intro j g hg
      fin_cases j
      · exact ac 1 g hg
      · exact ac 0 g hg
      · exact ac 2 g hg
    exact shut (trim_expensive_piece v hp Q P E (full_swap01 _ _ _ f) i io sw b no.1 lt)
  · have pq : ∀ g ∈ Q, val (v 0) (Q.erase g) ≤ val (v 0) P :=
      fun g hg => (val_erase_le _ (fun a => (hp 0 a).le) _ _ hg).trans eq.ge
    have qp : ∀ g ∈ P, val (v 0) (P.erase g) ≤ val (v 0) Q :=
      fun g hg => (val_erase_le _ (fun a => (hp 0 a).le) _ _ hg).trans eq.le
    exact shut (repair_above v hp P Q E f b no.1 no.2 pq qp
      (by rcases io with rfl|rfl;exact Or.inl ac;exact Or.inr ac))
  · exact shut (trim_expensive_piece v hp P Q E f i io ac b no.2 gt)

theorem full_at_fresh_seat (v : Pay) (hp : Positive v) {b : ℝ} (M : MaximalPotential v b)
    (T A B : Finset Gg) (fresh : b < val (v 0) T)
    (atT : Disjoint A T) (btT : Disjoint B T) (ab : Disjoint A B)
    (na : A.Nonempty) (nb : B.Nonempty)
    (aR : TwoRow.Pays (v 1) A T) (bR : TwoRow.Pays (v 2) B T)
    (aB : TwoRow.Pays (v 1) A B) (bA : TwoRow.Pays (v 2) B A) :
    ∃ Y : Stock, Full Y ∧ EFX v Y ∧ Y 0=T := by
  classical
  let D : Finset Gg := univ\T
  have asub : A ⊆ D := by simpa [D,Finset.subset_sdiff] using And.intro (subset_univ A) atT
  have bsub : B ⊆ D := by simpa [D,Finset.subset_sdiff] using And.intro (subset_univ B) btT
  obtain ⟨P,ps,_,_,aboveA,aboveB,pq,qp⟩ :=
    TwoRow.complete (v 1) (v 2) (fun g=>(hp 1 g).le) (fun g=>(hp 2 g).le) D A B asub bsub ab na nb aB bA
  let Q := D\P
  have tp : Disjoint T P := disjoint_left.mpr (fun g ht h => (mem_sdiff.mp (ps h)).2 ht)
  have tq : Disjoint T Q := disjoint_left.mpr (fun g ht h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 ht)
  have dpq : Disjoint P Q := disjoint_left.mpr (fun _ h g => (mem_sdiff.mp g).2 h)
  have cover (g : Gg) : g ∈ T ∨ g ∈ P ∨ g ∈ Q := by
    by_cases ht : g ∈ T
    · exact Or.inl ht
    by_cases h : g ∈ P
    · exact Or.inr (Or.inl h)
    exact Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,ht⟩,h⟩))
  have f := full_three T P Q tp tq dpq cover
  have pR : Accepts v 1 ![T,P,Q] 1 := by
    intro j g hg;fin_cases j
    · exact (aR g hg).trans aboveA
    · exact val_erase_le _ (fun g=>(hp 1 g).le) _ _ hg
    · exact pq g hg
  have qR : Accepts v 2 ![T,P,Q] 2 := by
    intro j g hg;fin_cases j
    · exact (bR g hg).trans aboveB
    · exact qp g hg
    · exact val_erase_le _ (fun g=>(hp 2 g).le) _ _ hg
  have cP := (strict_potential_cap v hp M T P Q f 2 (Or.inr rfl) qR).resolve_left (not_le_of_gt fresh)
  have ff := full_three T Q P tq tp dpq.symm (fun g => by rcases cover g with h|h|h;exact Or.inl h;exact Or.inr (Or.inr h);exact Or.inr (Or.inl h))
  have pR' : Accepts v 1 ![T,Q,P] 2 := by
    intro j g hg;fin_cases j
    · exact pR 0 g hg
    · exact pR 2 g hg
    · exact pR 1 g hg
  have cQ := (strict_potential_cap v hp M T Q P ff 1 (Or.inl rfl) pR').resolve_left (not_le_of_gt fresh)
  have first : Accepts v 0 ![T,P,Q] 0 := by
    apply favorite_accepts _ (fun i g=>(hp i g).le)
    intro j;fin_cases j
    · exact le_rfl
    · exact cP.trans fresh.le
    · exact cQ.trans fresh.le
  refine ⟨![T,P,Q],f,?_,rfl⟩
  intro i;fin_cases i
  · exact first
  · exact pR
  · exact qR

end AllocationTheory.AllInventory
