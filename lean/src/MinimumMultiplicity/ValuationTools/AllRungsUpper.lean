import MinimumMultiplicity.ValuationTools.FamilyPhysical
import MinimumMultiplicity.ValuationTools.FamilyLedger
namespace ValuationTools.SharpFamily
open Finset ValuationTools.TwoCuts
def layout {k : Nat} (d : I) : Goods k → I := Sum.elim ![0,1,2,d] (fun _ => 0)
theorem extra_layout {k : Nat} (d j : I) : counts (layout (k:=k) d) j = if j = 0 then k else 0 := by
  by_cases h : j = 0
  · subst j;simp [counts,layout]
  · simp [counts,layout,h,Ne.symm h]

theorem all_strict_envy_free {k : Nat} (d i j : I) (ij : i ≠ j) :
    TwoCuts.val (realPrice k i) (rece (layout d) j) < TwoCuts.val (realPrice k i) (rece (layout d) i) := by
  rw [pay_eq,pay_eq]
  exact_mod_cast (show pay k i (marks (layout d)) (counts (layout d)) j < pay k i (marks (layout d)) (counts (layout d)) i by
    simp only [pay,extra_layout]
    fin_cases i <;> fin_cases j <;> fin_cases d <;> simp_all [core,extra,marks,layout] <;> omega)

theorem all_envy_free {k : Nat} (d i j : I) :
    TwoCuts.val (realPrice k i) (rece (layout d) j) ≤ TwoCuts.val (realPrice k i) (rece (layout d) i) := by
  by_cases e : i = j
  · subst j;exact le_rfl
  · exact (all_strict_envy_free d i j e).le

theorem layout_efx {k : Nat} (d : I) : physicalEFX (realPrice k) (layout d) := by
  intro i j ij g hg
  have e := val_erase (w:=realPrice k i) hg
  have nn : 0 ≤ realPrice k i g := Nat.cast_nonneg _
  exact (by linarith [all_envy_free (k:=k) d i j])

theorem shape {k : Nat} (X : Goods k → I) (ef : physicalEFX (realPrice k) X) :
    X = layout (X (Sum.inl 3)) := by
  obtain ⟨h0,h1,h2,n1,n2⟩ := exact_of_ledger k _ _ (ledger_of_EFX X ef)
  funext g
  cases g with
  | inl j =>
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · rfl
  | inr t =>
    change X (Sum.inr t) = 0
    have nonempty (j : I) (hj : X (Sum.inr t) = j) : 0 < counts X j := by
      apply Finset.card_pos.mpr
      exact ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ t,hj⟩⟩
    rcases (by decide : ∀ y : I, y = 0 ∨ y = 1 ∨ y = 2) (X (Sum.inr t)) with eq|eq|eq
    · exact eq
    · have z := nonempty 1 eq;omega
    · have z := nonempty 2 eq;omega

noncomputable def fairMaps (k : Nat) : Finset (Goods k → I) := by
  classical exact univ.filter (physicalEFX (realPrice k))
theorem exact_three (k : Nat) : (fairMaps k).card = 3 := by
  classical
  have eq : fairMaps k = univ.image (layout (k:=k)) := by
    ext X
    constructor
    · intro h
      have ef : physicalEFX (realPrice k) X := (Finset.mem_filter.mp h).2
      exact Finset.mem_image.mpr ⟨_,mem_univ _,(shape X ef).symm⟩
    · intro h
      obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨mem_univ _,layout_efx _⟩
  have inj : Function.Injective (@layout k) := by
    intro x y h; exact congrFun h (Sum.inl 3)
  rw [eq,Finset.card_image_of_injective _ inj]
  decide
theorem two_houses (k : Nat) : rece (layout (k:=k) 0) 1 = {Sum.inl 1} ∧
    rece (layout (k:=k) 0) 2 = {Sum.inl 2} := by
  constructor <;> ext g <;> cases g with
  | inl t => fin_cases t <;> simp [layout]
  | inr t => simp [layout]
end ValuationTools.SharpFamily
