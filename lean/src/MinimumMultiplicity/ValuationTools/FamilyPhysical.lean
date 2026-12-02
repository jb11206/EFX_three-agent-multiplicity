import MinimumMultiplicity.ValuationTools.FamilyMarket
namespace ValuationTools.SharpFamily
open Finset ValuationTools.TwoCuts
abbrev Goods (k : Nat) := Fin 4 ⊕ Fin k
def natPrice (k : Nat) (i : I) : Goods k → Nat := Sum.elim (core k i) (fun _ => extra i)
def realPrice (k : Nat) (i : I) (g : Goods k) : ℝ := natPrice k i g
def marks {k : Nat} (X : Goods k → I) : Marks := fun g => X (Sum.inl g)
def counts {k : Nat} (X : Goods k → I) (j : I) : Nat :=
  (univ.filter (fun e : Fin k => X (Sum.inr e) = j)).card

theorem pay_eq {k : Nat} (X : Goods k → I) (i j : I) :
    TwoCuts.val (realPrice k i) (rece X j) = (pay k i (marks X) (counts X) j : ℝ) := by
  classical
  have h1 : ∑ g : Fin k, (if X (Sum.inr g) = j then extra i else 0) = counts X j * extra i := by
    rw [← Finset.sum_filter];simp [counts]
  have h2 : (∑ g : Goods k, if X g = j then natPrice k i g else 0) = pay k i (marks X) (counts X) j := by
    rw [Fintype.sum_sum_type,Fin.sum_univ_four]
    simp only [natPrice,Sum.elim_inl,Sum.elim_inr,marks,pay,h1] <;> rfl
  rw [←h2,Nat.cast_sum]
  simp only [TwoCuts.val,realPrice,rece,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro g hg;by_cases h : X g = j <;> simp [h]

theorem sum_counts {k : Nat} (X : Goods k → I) : counts X 0 + counts X 1 + counts X 2 = k := by
  have h := Finset.sum_fiberwise (univ : Finset (Fin k)) (fun g => X (Sum.inr g)) (fun _ => (1 : Nat))
  simpa [counts,Fin.sum_univ_three] using h

theorem ledger_of_EFX {k : Nat} (X : Goods k → I) (good : physicalEFX (realPrice k) X) :
    Ledger k (marks X) (counts X) := by
  have tar (i : I) (g : Goods k) (ni : i ≠ X g) :
      pay k i (marks X) (counts X) (X g) ≤ pay k i (marks X) (counts X) i + natPrice k i g := by
    have mem : g ∈ rece X (X g) := (mem_rece X (X g) g).mpr rfl
    have m := good i (X g) ni g mem
    have n := val_erase (w:=realPrice k i) mem
    rw [pay_eq] at m n
    have result : (pay k i (marks X) (counts X) (X g) : ℝ) ≤
        (pay k i (marks X) (counts X) i : ℝ) + (natPrice k i g : ℝ) := by
      change _ + (natPrice k i g : ℝ) = _ at n
      linarith
    exact_mod_cast result
  constructor
  · exact sum_counts X
  · intro i g ne
    exact tar i (Sum.inl g) ne.symm
  · intro i j ij ne
    obtain ⟨g,hg⟩ := Finset.card_pos.mp ne
    have id : X (Sum.inr g) = j := (Finset.mem_filter.mp hg).2
    simpa [id,natPrice] using tar i (Sum.inr g) (by simpa only [id] using ij)
end ValuationTools.SharpFamily
