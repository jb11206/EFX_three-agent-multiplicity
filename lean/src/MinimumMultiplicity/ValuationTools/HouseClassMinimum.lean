import MinimumMultiplicity.ValuationTools.AllRungsUpper
import MinimumMultiplicity.ValuationTools.TwoSingletonsPhysical
namespace ValuationTools.TwoHouse
open Finset ValuationTools.TwoCuts
variable {G : Type} [Fintype G] [DecidableEq G]
noncomputable def fairSet (a : I → G → ℝ) : Finset (G → I) := by
  classical exact univ.filter (physicalEFX a)
theorem tally (a : I → G → ℝ) (three : PhysicalThree a) : 3 ≤ (fairSet a).card := by
  classical
  obtain ⟨X,Y,Z,xy,xz,yz,ex,ey,ez⟩ := three
  have le : ({X,Y,Z} : Finset (G → I)) ⊆ fairSet a := by
    intro U h
    simp only [mem_insert,mem_singleton] at h
    have ef : physicalEFX a U := h.elim (fun q => q ▸ ex) (fun k => k.elim (fun q => q ▸ ey) (fun q => q ▸ ez))
    exact mem_filter.mpr ⟨mem_univ _,ef⟩
  simpa [xy,xz,yz] using card_le_card le
def HasTwoHouses (a : I → G → ℝ) : Prop :=
  ∃ (X : G → I) (w i j : I) (b c : G), physicalEFX a X ∧ w ≠ i ∧ w ≠ j ∧ i ≠ j ∧
    rece X i = {b} ∧ rece X j = {c} ∧ 2 ≤ (rece X w).card
def houseCounts (k : Nat) : Set Nat := {t | ∃ a : I → SharpFamily.Goods k → ℝ,
  (∀ i g, 0 ≤ a i g) ∧ HasTwoHouses a ∧ (fairSet a).card = t}

theorem exact_house_class (k : Nat) : IsLeast (houseCounts k) 3 := by
  constructor
  · let X := SharpFamily.layout (k:=k) 0
    have hs := SharpFamily.two_houses k
    have wide : 2 ≤ (rece X 0).card := by
      apply Nat.succ_le_of_lt
      apply Finset.one_lt_card.mpr
      refine ⟨Sum.inl 0,(mem_rece _ _ _).mpr rfl,Sum.inl 3,(mem_rece _ _ _).mpr rfl,?_⟩
      exact fun e => (by decide : (0 : Fin 4) ≠ 3) (Sum.inl.inj e)
    refine ⟨SharpFamily.realPrice k,(fun i g => Nat.cast_nonneg _),?_,SharpFamily.exact_three k⟩
    exact ⟨X,0,1,2,Sum.inl 1,Sum.inl 2,SharpFamily.layout_efx _,by decide,by decide,by decide,hs.1,hs.2,wide⟩
  · rintro t ⟨a,nn,⟨X,w,i,j,b,c,ef,wi,wj,ij,one,two,wide⟩,rfl⟩
    exact tally a (three_of_any_two_houses a nn X ef wi wj ij b c one two wide)
end ValuationTools.TwoHouse
