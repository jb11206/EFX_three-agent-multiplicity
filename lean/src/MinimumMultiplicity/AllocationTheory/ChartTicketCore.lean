import MinimumMultiplicity.AllocationTheory.ChartQuote
import MinimumMultiplicity.AllocationTheory.ReceiptTicketCore
import MinimumMultiplicity.AllocationTheory.ThreeMaps

namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

def Qualified (v : Price) (b : Agent → ℝ) (X : Bills) (i j : Agent) : Prop :=
  Accepts v i X j ∧ b i≤val (v i) (X i) ∧ b i≤val (v i) (X j)

theorem qualified_primary_le (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (i : Agent) (same : X i=Y i) :
    b i≤val (v i) (X i) := by
  rcases c.matched i with ⟨j,_,_,h,_⟩ | ⟨j,_,_,h,_⟩
  · exact h
  · simpa only [←same] using h

theorem quote_forwards (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (i j : Agent) (ji : j≠i)
    (fx : Full X) (ex : EFX v X) (h : Accepts v i X j) :
    val (v i) (X i)≤b i ∨ val (v i) (X j)≤b i :=
  min_le_iff.mp (row_potential_ge_acceptable_pair v i (c.max i) X fx ex j ji h)

theorem foreign_test_acceptance (v : Price) (p : Positive v) (X : Bills) (i j : Agent)
    (all : ∀ t≠j, ∀ g∈X t, val (v i) ((X t).erase g)≤val (v i) (X j)) :
    Accepts v i X j := by
  intro t g hg
  by_cases e : t=j
  · subst t
    exact val_erase_le (v i) (fun u=>(p i u).le) g (X j) hg
  · exact all t e g hg

theorem no_complete_other (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (Z : Bills) (zf : Full Z)
    (zx : Z≠X) (zy : Z≠Y) (paid : ∀ i, Accepts v i Z i) : False :=
  (c.exclusive Z zf paid).elim zx zy

theorem no_strict_bank_other (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (i : Agent) (Z : Bills) (zf : Full Z)
    (zx : Z≠X) (zy : Z≠Y) (high : b i<val (v i) (Z i))
    (paid : ∀ j≠i, Accepts v j Z j) : False :=
  no_complete_other v c Z zf zx zy (strict_receipt v c.pos i (c.max i) Z zf paid high)

def OldCatalogue (X Y : Bills) (K : Finset G) : Prop :=
  (∃ i, K=X i) ∨ ∃ i, K=Y i

theorem old_catalogue_valid (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) : OnlyReceipts v (OldCatalogue X Y) := by
  intro Z zf ze i
  rcases c.exclusive Z zf ze with rfl | rfl
  · exact Or.inl ⟨i,rfl⟩
  · exact Or.inr ⟨i,rfl⟩

theorem no_stable_bank_other (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (i : Agent) (Z : Bills) (zf : Full Z)
    (zx : Z≠X) (zy : Z≠Y) (high : b i≤val (v i) (Z i))
    (paid : ∀ j≠i, Accepts v j Z j)
    (exclude : ∀ j≠i, ∀ K ⊆ Z j, OldCatalogue X Y K → val (v i) K≤b i) : False :=
  no_complete_other v c Z zf zx zy (stable_receipt v c.pos i (c.max i) Z zf paid high
    _ (old_catalogue_valid v c) exclude)

theorem whole_guard_with_catalogue (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (i j o : Agent)
    (ij : i≠j) (io : i≠o) (jo : j≠o)
    (Z : Bills) (zf : Full Z) (atLeast : b i≤val (v i) (Z i))
    (observer : Accepts v o Z o)
    (exclude : ∀ K ⊆ Z j, OldCatalogue X Y K → val (v i) K≤b i) :
    val (v i) (Z j)≤b i := by
  by_cases h : b i<val (v i) (Z i)
  · exact (row_one_outsider_price_cap v c.pos i j o ij io jo Z zf (c.max i) observer).resolve_left
      (not_le_of_gt h)
  · have eq : val (v i) (Z i)=b i := le_antisymm (not_lt.mp h) atLeast
    have d1 := full_disjoint Z zf ij
    have d2 := full_disjoint Z zf io
    have d3 := full_disjoint Z zf jo
    have cover : Z i ∪ Z j ∪ Z o = univ := by
      ext g
      simp only [mem_union,mem_univ,iff_true]
      obtain ⟨a,ga,_⟩ := zf.2 g (mem_univ _)
      by_cases ai : a=i
      · exact Or.inl (Or.inl (ai ▸ ga))
      · by_cases aj : a=j
        · exact Or.inl (Or.inr (aj ▸ ga))
        · have eq : a=o := only_third i j o a ij io jo ai aj
          exact Or.inr (eq ▸ ga)
    apply row_rival_at_exact_floor v c.pos i (c.max i) (Z i) (Z j) (Z o)
      ⟨d1,d2,d3,cover⟩ eq o io.symm (observer i) (observer j)
      _ (old_catalogue_valid v c) exclude

theorem literal_head_guard_with_catalogue (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (i j o : Agent)
    (ij : i≠j) (io : i≠o) (jo : j≠o)
    (Z W : Bills) (wf : Full W) (g : G) (_hg : g∈Z j)
    (si : W i=Z i) (sj : W j=(Z j).erase g) (so : W o=insert g (Z o))
    (atLeast : b i≤val (v i) (Z i)) (obs : Accepts v o Z o)
    (exclude : ∀ K ⊆ (Z j).erase g, OldCatalogue X Y K → val (v i) K≤b i) :
    val (v i) ((Z j).erase g)≤b i := by
  have ps (t : G) : 0≤v o t := (c.pos o t).le
  have grow : val (v o) (Z o)≤val (v o) (W o) := by
    rw [so]
    exact val_mono (v o) ps (subset_insert g _)
  have pay : Accepts v o W o := by
    intro t u hu
    by_cases tx : t=o
    · subst t
      exact val_erase_le (v o) ps u (W o) hu
    · have sub : W t⊆Z t := by
        by_cases ti : t=i
        · subst t
          exact si ▸ subset_refl _
        · have tj : t=j := only_third i o j t io ij jo.symm ti tx
          subst t
          rw [sj]
          exact erase_subset _ _
      have head : (W t).erase u⊆(Z t).erase u := by
        intro a ha
        exact mem_erase.mpr ⟨(mem_erase.mp ha).1,sub (mem_erase.mp ha).2⟩
      exact (val_mono (v o) ps head).trans ((obs t u (sub hu)).trans grow)
  rw [←sj]
  exact whole_guard_with_catalogue v c i j o ij io jo W wf (by rwa [si])
    pay (by simpa only [sj] using exclude)

end AllocationTheory.AllInventory

namespace AllocationTheory.AllInventory
open Finset
open ValuationTools.FiniteRepricing

theorem owner_pair_alls {v : Fin 3 → Fin 9 → ℝ} {b : Fin 3 → ℝ}
    {X Y : Fin 3 → Finset (Fin 9)} (c : QuotePair v b X Y) :
    ∀ B, Fair v B → B=physicalOwner X c.fullX ∨ B=physicalOwner Y c.fullY := by
  intro B h
  let W : Fin 3 → Finset (Fin 9) := packet B
  have wf : Full W := by
    refine ⟨fun _ => subset_univ _,?_⟩
    intro g _
    refine ⟨B g,?_,?_⟩
    · simp [W,packet]
    · intro a ha
      simpa [W,packet] using (show B g=a from (mem_filter.mp ha).2).symm
  have we : EFX v W := by
    intro i j g hg
    by_cases ij : i=j
    · subst j
      exact val_erase_le (v i) (fun t => (c.pos i t).le) g (W i) hg
    · exact h i j ij g hg
  have identify : physicalOwner W wf=B := by
    funext g
    have d : g∈W (physicalOwner W wf g) := by
      rw [←physical_packet W wf]
      simp [packet]
    exact (by simpa [W,packet] using d : B g=physicalOwner W wf g).symm
  have hcong (U V : Fin 3 → Finset (Fin 9)) (uf : Full U) (vf : Full V) (eq : U=V) :
      physicalOwner U uf=physicalOwner V vf := by subst V; rfl
  rcases c.exclusive W wf we with e | e
  · exact Or.inl (identify.symm.trans (hcong W X wf c.fullX e))
  · exact Or.inr (identify.symm.trans (hcong W Y wf c.fullY e))

end AllocationTheory.AllInventory
