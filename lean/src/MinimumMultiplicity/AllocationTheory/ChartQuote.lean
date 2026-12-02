import MinimumMultiplicity.AllocationTheory.RowPotentialPermute
import MinimumMultiplicity.AllocationTheory.FloorTrim

namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

structure QuotePair (v : Price) (b : Agent → ℝ) (X Y : Bills) : Prop where
  pos : Positive v
  gen : ∀ i, DistinctRow (v i)
  fullX : Full X
  fullY : Full Y
  fairX : EFX v X
  fairY : EFX v Y
  max : ∀ i, RowPotential v i (b i)
  matched : ∀ i, FloorAlternate v i X (b i) ∨ FloorAlternate v i Y (b i)
  exclusive : ∀ Z : Bills, Full Z → EFX v Z → Z=X ∨ Z=Y

theorem only_third : ∀ (i j o t : Agent), i≠j → i≠o → j≠o → t≠i → t≠j → t=o := by decide

theorem full_named_cut (Z : Bills) (zf : Full Z) (i j o : Agent)
    (ij : i≠j) (io : i≠o) (jo : j≠o) :
    FloorTrim.Cut univ (Z i) (Z j) (Z o) := by
  refine ⟨full_disjoint Z zf ij,full_disjoint Z zf io,full_disjoint Z zf jo,?_⟩
  ext g
  simp only [mem_union,mem_univ,iff_true]
  obtain ⟨a,ga,_⟩ := zf.2 g (mem_univ _)
  by_cases ai : a=i
  · exact Or.inl (Or.inl (ai ▸ ga))
  · by_cases aj : a=j
    · exact Or.inl (Or.inr (aj ▸ ga))
    · exact Or.inr (only_third i j o a ij io jo ai aj ▸ ga)

end AllocationTheory.AllInventory
