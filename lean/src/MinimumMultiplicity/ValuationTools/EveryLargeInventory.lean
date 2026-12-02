import MinimumMultiplicity.ValuationTools.HouseClassPositive
namespace ValuationTools.TwoHouse
open Finset ValuationTools.TwoCuts
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
theorem pulled_rece (e : A ≃ B) (X : B → I) (j : I) :
    rece (pull e X) j = (rece X j).map e.symm.toEmbedding := by
  ext g;constructor
  · intro h
    exact Finset.mem_map.mpr ⟨e g,(mem_rece _ _ _).mpr ((mem_rece (pull e X) j g).mp h),e.symm_apply_apply g⟩
  · intro h
    obtain ⟨b,hb,eq⟩ := Finset.mem_map.mp h
    change e.symm b = g at eq
    rw [←eq]
    simpa [pull] using (mem_rece _ _ _).mp hb
theorem pulled_houses (e : A ≃ B) (v : I → B → ℝ) (old : HasTwoHouses v) :
    HasTwoHouses (fun i g => v i (e g)) := by
  obtain ⟨X,w,i,j,b,c,ef,wi,wj,ij,ob,oc,ww⟩ := old
  refine ⟨pull e X,w,i,j,e.symm b,e.symm c,transfer e ef,wi,wj,ij,?_,?_,?_⟩
  · simp [pulled_rece,ob]
  · simp [pulled_rece,oc]
  · simpa only [pulled_rece,Finset.card_map] using ww

theorem pulled_count (e : A ≃ B) (v : I → B → ℝ) :
    (fairSet (fun i g => v i (e g))).card = (fairSet v).card := by
  classical
  have inj : Function.Injective (pull e : (B → I) → A → I) := by
    intro X Y eq;funext g;simpa [pull] using congrFun eq (e.symm g)
  have eq : fairSet (fun i g => v i (e g)) = (fairSet v).image (pull e) := by
    ext X
    constructor
    · intro h
      have old : physicalEFX (fun i g => v i (e g)) X := (Finset.mem_filter.mp h).2
      have transferred : physicalEFX v (pull e.symm X) := by simpa using transfer e.symm old
      refine Finset.mem_image.mpr ⟨pull e.symm X,Finset.mem_filter.mpr ⟨mem_univ _,transferred⟩,?_⟩
      funext g;simp [pull]
    · intro h
      obtain ⟨Y,ef,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨mem_univ _,transfer e (Finset.mem_filter.mp ef).2⟩
  rw [eq,Finset.card_image_of_injective _ inj]
theorem pulled_generic (e : A ≃ B) (w : B → ℝ) (h : Function.Injective (TwoCuts.val w)) :
    Function.Injective (TwoCuts.val (fun g => w (e g))) := by
  intro S T eq
  apply Finset.map_injective e.toEmbedding
  apply h
  simpa [TwoCuts.val] using eq

theorem positive_witness_everywhere (G : Type) [Fintype G] [DecidableEq G]
    (large : 4 ≤ Fintype.card G) :
    ∃ v : I → G → ℝ, (∀ i g, 0 < v i g) ∧ (∀ i, Function.Injective (TwoCuts.val (v i))) ∧
      HasTwoHouses v ∧ (fairSet v).card = 3 := by
  classical
  let k := Fintype.card G - 4
  have size : Fintype.card G = Fintype.card (SharpFamily.Goods k) := by
    simp [SharpFamily.Goods,k];omega
  let e := Fintype.equivOfCardEq size
  obtain ⟨v,pos,generic,house,card⟩ := (exact_positive_house_class k).1
  exact ⟨fun i g => v i (e g),fun i g => pos _ _,fun i => pulled_generic e _ (generic i),
    pulled_houses e v house,(pulled_count e v).trans card⟩

theorem class_minimum_everywhere (G : Type) [Fintype G] [DecidableEq G]
    (large : 4 ≤ Fintype.card G) :
    IsLeast {z : Nat | ∃ v : I → G → ℝ, (∀ i g, 0 ≤ v i g) ∧
      HasTwoHouses v ∧ (fairSet v).card = z} 3 := by
  obtain ⟨v,pos,_,hh,cd⟩ := positive_witness_everywhere G large
  refine ⟨⟨v,fun i g => (pos i g).le,hh,cd⟩,?_⟩
  rintro t ⟨a,nn,⟨X,w,i,j,b,c,ef,wi,wj,ij,one,two,wide⟩,rfl⟩
  exact tally a (three_of_any_two_houses a nn X ef wi wj ij b c one two wide)
end ValuationTools.TwoHouse
