import MinimumMultiplicity.AllocationTheory.RotationSwap
namespace AllocationTheory.AllInventory
open Finset
variable {k:Nat}
local notation "G" => Fin (k+3)
local notation "Bills" => Agent→Finset G
local notation "Price" => Agent→G→ℝ

theorem paid_full_of_weak_bank_with_affordable_coseats (v : Price) {b : Agent → ℝ}
    {X Y Z : Bills} (c : QuotePair v b X Y)
    (i j o : Agent) (ij : i≠j) (io : i≠o) (jo : j≠o)
    (zf : Full Z) (weak : b i≤val (v i) (Z i)) (motion : X i≠Y i)
    (acceptJ : Accepts v j Z j) (acceptO : Accepts v o Z o)
    (noJ : ∀ T⊆Z j, AtCoseat X Y (Z i) T → val (v i) T≤b i)
    (noO : ∀ T⊆Z o, AtCoseat X Y (Z i) T → val (v i) T≤b i) : EFX v Z := by
  let r : Equiv.Perm Agent := Equiv.ofBijective ![i,j,o] ((by decide:∀i j o:Agent,i≠j→i≠o→j≠o→Function.Bijective (![i,j,o]:Agent→Agent)) i j o ij io jo)
  have all (u : Agent) : u=i ∨ u=j ∨ u=o := by
    obtain ⟨q,hq⟩ := r.surjective u
    fin_cases q
    · exact Or.inl hq.symm
    · exact Or.inr (Or.inl hq.symm)
    · exact Or.inr (Or.inr hq.symm)
  rcases weak.lt_or_eq with hi | same
  · apply strict_receipt v c.pos i (c.max i) Z zf ?_ hi
    intro a ne
    rcases all a with e|e|e
    · exact False.elim (ne e)
    · simpa only [e] using acceptJ
    · simpa only [e] using acceptO
  have jl := exact_old_coseat_guard v c i j o ij io jo Z zf same.symm
    (Or.inl motion) acceptO noJ
  have ol := exact_old_coseat_guard v c i o j io ij jo.symm Z zf same.symm
    (Or.inl motion) acceptJ noO
  intro a
  rcases all a with e|e|e
  · subst a
    intro d g hg
    rcases all d with ed|ed|ed
    · subst d
      exact val_erase_le (v i) (fun u=>(c.pos i u).le) g _ hg
    · subst d
      exact (val_erase_le (v i) (fun u=>(c.pos i u).le) g (Z j) hg).trans (jl.trans weak)
    · subst d
      exact (val_erase_le (v i) (fun u=>(c.pos i u).le) g (Z o) hg).trans (ol.trans weak)
  · subst a; exact acceptJ
  · subst a; exact acceptO

end AllocationTheory.AllInventory
