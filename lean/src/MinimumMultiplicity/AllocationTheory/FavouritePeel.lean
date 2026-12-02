import MinimumMultiplicity.ValuationTools.FiniteRepricing
import Mathlib.Data.Fintype.Sum

namespace AllocationTheory.FavouritePeel
open Finset ValuationTools.FiniteRepricing
variable {A G : Type} [Fintype A] [Fintype G] [DecidableEq A] [DecidableEq G]
abbrev Val (A G : Type) := A → (G ⊕ A) → ℝ
def old (v : Val A G) : A → G → ℝ := fun i g => v i (.inl g)
def mark (v : Val A G) (i j : A) := v i (.inr j)
def lift (X : G → A) : G ⊕ A → A := Sum.elim X id
theorem inject_lift : Function.Injective (@lift A G) := by
  intro X Y eq;funext g;exact congrFun eq (Sum.inl g)

theorem mem_packet_owner (X : G → A) (i : A) (g : G) : g∈packet X i ↔ X g=i :=
  ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨mem_univ _,h⟩⟩

def incl : G ↪ G ⊕ A := ⟨Sum.inl,Sum.inl_injective⟩
theorem packet_lift (X : G → A) (j : A) :
    packet (lift X) j = insert (.inr j) ((packet X j).map incl) := by
  ext z;cases z with
  | inl g => simp [mem_packet_owner,lift,incl,Finset.mem_map]
  | inr a => simp [mem_packet_owner,lift,incl,Finset.mem_map]

theorem payment_lift (v : Val A G) (i j : A) (X : G → A) :
    payment v i (packet (lift X) j) = payment (old v) i (packet X j) + mark v i j := by
  rw [packet_lift]
  have no : Sum.inr j ∉ (packet X j).map (@incl A G) := by simp [incl,Finset.mem_map]
  simp only [payment,ValuationTools.TwoCuts.val,Finset.sum_insert no,Finset.sum_map]
  dsimp [incl,old,mark];apply add_comm

theorem erase_bill (v : A → G → ℝ) (i : A) (S : Finset G) (g : G) (hg : g∈S) :
    payment v i (S.erase g) + v i g = payment v i S := Finset.sum_erase_add S (v i) hg

def markedEF (v : Val A G) : Prop := ∀ i j, i ≠ j → mark v i j ≤ mark v i i
def budget (v : Val A G) (X : G → A) : Prop :=
  ∀ i j : A, i≠j → payment (old v) i (packet X j) ≤ payment (old v) i (packet X i) + mark v i i

theorem exact_lift {v : Val A G} (em : markedEF v) {X : G → A} (ok : Fair (old v) X) :
    Fair v (lift X) ↔ budget v X := by
  constructor
  · intro ef i j ne
    have hm : Sum.inr j ∈ packet (lift X) j := (mem_packet_owner _ _ _).mpr rfl
    have f := ef i j ne _ hm
    have e := erase_bill v i _ _ hm
    rw [payment_lift] at e f
    change _ + mark v i j = _ at e
    linarith
  · intro H i j ne z hz
    have e := erase_bill v i _ _ hz
    rw [payment_lift] at e ⊢
    cases z with
    | inr a =>
      have aj : a=j := (Finset.mem_filter.mp hz).2
      subst a
      change _ + mark v i j = _ at e
      linarith [H i j ne]
    | inl g =>
      have hg : g∈packet X j := Finset.mem_filter.mpr ⟨mem_univ _,(Finset.mem_filter.mp hz).2⟩
      have f := ok i j ne g hg
      have q := erase_bill (old v) i _ _ hg
      change _ + old v i g = _ at e
      linarith [em i j ne]

theorem budget_of_cheap {v : Val A G} (nn : Nonnegative v) {X : G → A} (ok : Fair (old v) X)
    (cheap : ∀ i j, i≠j → (packet X j).Nonempty → ∃ g ∈ packet X j, old v i g≤mark v i i) :
    budget v X := by
  intro i j ne
  by_cases q : (packet X j).Nonempty
  · obtain ⟨g,hg,lo⟩ := cheap i j ne q
    have e := erase_bill (old v) i _ _ hg
    linarith [ok i j ne g hg]
  · rw [Finset.not_nonempty_iff_eq_empty.mp q]
    have a := ValuationTools.TwoCuts.val_nonneg (fun g => nn i (.inl g)) (packet X i)
    have b := nn i (.inr i)
    simpa only [payment,ValuationTools.TwoCuts.val,sum_empty,mark,old] using add_nonneg a b

noncomputable def goodInputs (v : Val A G) : Finset (G → A) := by
  classical exact (fairMaps (old v)).filter (budget v)

theorem count_good_inputs (v : Val A G) (em : markedEF v) : (goodInputs v).card ≤ count v := by
  classical
  have sub : (goodInputs v).image lift ⊆ fairMaps v := by
    intro Z hm
    obtain ⟨X,oldx,rfl⟩ := mem_image.mp hm
    obtain ⟨f,h⟩ := mem_filter.mp oldx
    exact mem_filter.mpr ⟨mem_univ _,(exact_lift em (mem_filter.mp f).2).mpr h⟩
  have card := card_le_card sub
  rwa [Finset.card_image_of_injective _ inject_lift] at card

end AllocationTheory.FavouritePeel
