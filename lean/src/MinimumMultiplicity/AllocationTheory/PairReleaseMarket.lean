import MinimumMultiplicity.AllocationTheory.PairReleasePhysical
namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "Gg" => Fin (k+3)
local notation "Pay" => (Agent → Gg → ℝ)
local notation "Bundles" => (Agent → Finset Gg)

def OutsideBoth (v : Pay) (T D : Finset Gg) : Prop :=
  ∃ Y, Full Y ∧ EFX v Y ∧ Y 0≠T ∧ Y 0≠D

theorem outside_flip (v : Pay) (T D : Finset Gg) (h : OutsideBoth (rowPrice flip12 v) T D) :
    OutsideBoth v T D := by
  obtain ⟨X,f,e,t,d⟩ := h
  have z : flip12.symm 0=0 := flip12.injective (by rw [Equiv.apply_symm_apply];rfl)
  exact ⟨reorder X flip12.symm,full_reorder X f _,fair_back _ _ e,by simpa [reorder,z] using t,
    by simpa [reorder,z] using d⟩

theorem repair_outside (v : Pay) (nn : ∀ i g,0≤v i g) (s l q g : Gg) (lq : l≠q) (R : Finset Gg)
    (h : Full (![{s},{l,q},R]:Bundles)) (mg : g∈R)
    (aS : Accepts v 0 ![{s},{l,q},R] 0)
    (aCost : v 0 g≤v 0 s)
    (Bcost : ∀ t∈({s,l,q,g}:Finset Gg), v 1 t≤val (v 1) (R.erase g))
    (Ccost : v 2 s≤val (v 2) {g,q} ∧ v 2 l≤val (v 2) {g,q} ∧ Heads (v 2) (R.erase g) (val (v 2) {g,q})) :
    OutsideBoth v {s} {l,q} := by
  let X : Bundles := ![{s},{l,q},R]
  have ml : l∈X 1 := Finset.mem_insert_self _ _
  have mq : q∈X 1 := by simp [X]
  have ms : s∈X 0 := by simp [X]
  have ls := different_goods_of_different_rows X h (by decide : (1:Agent)≠0) ml ms
  have gq := different_goods_of_different_rows X h (by decide : (2:Agent)≠1) mg mq
  have sN : s∉X 1 := fun hh => (by decide : (0:Agent)≠1) (full_owner_unique X h ms hh)
  have aR : Heads (v 0) (R.erase g) (v 0 s) := by
    intro y my
    have H := aS 2 y (Finset.mem_of_mem_erase my)
    have B : val (v 0) (R.erase y)≤v 0 s := by simpa [val] using H
    exact (head_mono (v 0) (nn 0) (Finset.erase_subset g R) y).trans B
  have aq : v 0 q≤v 0 s := by simpa [val,lq] using aS 1 l ml
  refine ⟨![{l,s},R.erase g,{g,q}],repair_recut_full s l q g lq R h mg,
    repair_efx v nn _ _ _ _ ls gq R aR aq aCost Bcost Ccost.1 Ccost.2.1 Ccost.2.2,?_,?_⟩
  · intro eq
    have m : l∈({s}:Finset Gg) := eq ▸ Finset.mem_insert_self l {s}
    exact ls (Finset.mem_singleton.mp m)
  · intro eq
    have ee : ({l,s}:Finset Gg)={l,q} := eq
    have mm : s∈({l,q}:Finset Gg) := ee ▸ (show s∈({l,s}:Finset Gg) by simp)
    exact sN mm

theorem small_tail_atom (w : Gg → ℝ) (nn : ∀ a,0≤w a) {R : Finset Gg} {g : Gg}
    (wide : 2≤R.card) (mg : g∈R) (mn : ∀ u∈R,w g≤w u) : w g≤val w (R.erase g) := by
  have pos : 0<(R.erase g).card := by rw [Finset.card_erase_of_mem mg];omega
  obtain ⟨z,mz⟩ := Finset.card_pos.mp pos
  exact (mn z (Finset.mem_of_mem_erase mz)).trans (singleton_floor w nn mz)

theorem covers_atom_in_large_tail (v : Pay) (nn : ∀ i g,0≤v i g) (s a b g : Gg)
    (R : Finset Gg) (wide : 2≤R.card) (mg : g∈R)
    (old : Accepts v 0 ![{s},{a,b},R] 0) : v 0 g≤v 0 s := by
  have pos : 0<(R.erase g).card := by rw [Finset.card_erase_of_mem mg];omega
  obtain ⟨z,mz⟩ := Finset.card_pos.mp pos
  have gr : g∈R.erase z := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp mz).1.symm,mg⟩
  have old' := old 2 z (Finset.mem_of_mem_erase mz)
  exact (singleton_floor (v 0) (nn 0) gr).trans (by simpa [val] using old')

theorem atom_bills (w : Gg → ℝ) (nn : ∀ j,0≤w j) (s l q g : Gg) (cap : ℝ)
    (s1 : w s≤cap) (d : val w {l,q}≤cap) (p : w g≤cap) :
    ∀ j∈({s,l,q,g}:Finset Gg),w j≤cap := by
  intro j m;simp only [Finset.mem_insert,Finset.mem_singleton] at m
  rcases m with e|e|e|e <;> subst j
  · exact s1
  · exact (singleton_floor w nn (Finset.mem_insert_self l {q})).trans d
  · exact (singleton_floor w nn (show q∈({l,q}:Finset Gg) by simp)).trans d
  · exact p
end AllocationTheory.AllInventory
