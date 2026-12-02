import MinimumMultiplicity.ValuationTools.FamilyPerturb
import MinimumMultiplicity.ValuationTools.HouseClassMinimum
namespace ValuationTools.TwoHouse
open Finset ValuationTools.TwoCuts
def genericHouseCounts (k : Nat) : Set Nat := {t | ∃ a : I → SharpFamily.Goods k → ℝ,
  (∀ i g, 0 < a i g) ∧ (∀ i, Function.Injective (TwoCuts.val (a i))) ∧
    HasTwoHouses a ∧ (fairSet a).card = t}

theorem exact_positive_house_class (k : Nat) : IsLeast (genericHouseCounts k) 3 := by
  constructor
  · let X := SharpFamily.layout (k:=k) 0
    have hs := SharpFamily.two_houses k
    have wide : 2 ≤ (rece X 0).card := by
      apply Nat.succ_le_of_lt
      apply Finset.one_lt_card.mpr
      refine ⟨Sum.inl 0,(mem_rece _ _ _).mpr rfl,Sum.inl 3,(mem_rece _ _ _).mpr rfl,?_⟩
      exact fun e => (by decide : (0 : Fin 4) ≠ 3) (Sum.inl.inj e)
    refine ⟨SharpFamily.sharpPositive k,SharpFamily.pos_atoms,SharpFamily.subset_generic,?_,SharpFamily.positive_exact_three k⟩
    exact ⟨X,0,1,2,Sum.inl 1,Sum.inl 2,(SharpFamily.positive_iff X).mpr (SharpFamily.layout_efx _),
      by decide,by decide,by decide,hs.1,hs.2,wide⟩
  · rintro t ⟨a,positive,_,two,card⟩
    exact (exact_house_class k).2 ⟨a,(fun i g => (positive i g).le),two,card⟩
end ValuationTools.TwoHouse
