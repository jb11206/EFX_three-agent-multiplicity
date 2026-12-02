import MinimumMultiplicity.ValuationTools.Core
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

namespace ValuationTools.TwoCuts
open Finset
variable {G : Type} [Fintype G] [DecidableEq G]
def val (w : G → ℝ) (S : Finset G) : ℝ := ∑ x ∈ S, w x
def nontriv (S : Finset G) : Prop := S.Nonempty ∧ Sᶜ.Nonempty
def accepts (w : G → ℝ) (S : Finset G) : Prop :=
  ∀ g ∈ Sᶜ, val w (Sᶜ.erase g) ≤ val w S
def both (w : G → ℝ) (S : Finset G) : Prop := accepts w S ∧ accepts w Sᶜ

theorem val_nonneg {w : G → ℝ} (nn : ∀ g, 0 ≤ w g) (S : Finset G) : 0 ≤ val w S := by
  induction S using Finset.induction_on with
  | empty => simp [val]
  | insert a s h ih => simpa [val,h] using add_nonneg (nn a) ih

theorem val_erase {w : G → ℝ} {s : Finset G} {g : G} (h : g ∈ s) :
    val w (s.erase g) + w g = val w s := Finset.sum_erase_add s w h

theorem accepts_rich {w : G → ℝ} (nn : ∀ g, 0 ≤ w g) {S : Finset G}
    (hi : val w Sᶜ ≤ val w S) : accepts w S := by
  intro g hg
  have h := val_erase (w:=w) hg
  linarith [nn g]

theorem balanced (w : G → ℝ) (nn : ∀ g, 0 ≤ w g) {x y : G} (xy : x ≠ y) :
    ∃ S : Finset G, nontriv S ∧ both w S := by
  classical
  let H (S : Finset G) := nontriv S ∧ val w Sᶜ ≤ val w S
  let gap (S : Finset G) := val w S - val w Sᶜ
  let D := Finset.univ.filter H
  have dm (S : Finset G) : S ∈ D ↔ H S := by simp [D]
  have nt : nontriv ({x} : Finset G) := ⟨⟨x,by simp⟩, ⟨y,by simpa using Ne.symm xy⟩⟩
  have flip (S : Finset G) (h : nontriv S) : nontriv Sᶜ := ⟨h.2,by simpa using h.1⟩
  have orient (S : Finset G) (h : nontriv S) : S ∈ D ∨ Sᶜ ∈ D := by
    rcases le_total (val w Sᶜ) (val w S) with h1|h1
    · exact Or.inl ((dm _).mpr ⟨h,h1⟩)
    · exact Or.inr ((dm _).mpr ⟨flip _ h,by simpa using h1⟩)
  have dex : D.Nonempty := by
    rcases orient _ nt with h|h
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
  obtain ⟨U,hu,hmin⟩ := Finset.exists_min_image D gap dex
  let E := D.filter (fun S => gap S = gap U)
  have ue : U ∈ E := Finset.mem_filter.mpr ⟨hu,rfl⟩
  obtain ⟨S,se,hcard⟩ := Finset.exists_min_image E Finset.card ⟨U,ue⟩
  have es := Finset.mem_filter.mp se
  have HS := (dm S).mp es.1
  have opt (J : Finset G) (hJ : J ∈ D) : gap S ≤ gap J := es.2 ▸ hmin _ hJ
  refine ⟨S,HS.1,accepts_rich nn HS.2,?_⟩
  intro g hg
  simp only [compl_compl] at hg ⊢
  by_contra! bad
  let L := S.erase g
  have ng : g ∉ Sᶜ := by simpa using hg
  have ls : val w L + w g = val w S := val_erase hg
  have pp : Lᶜ = insert g Sᶜ := by ext z; by_cases eq : z = g <;> simp [L,eq]
  have lc : val w Lᶜ = w g + val w Sᶜ := by rw [pp]; exact Finset.sum_insert ng
  have lne : L.Nonempty := by
    by_contra! no
    have eq : L = ∅ := no
    have z : val w L = 0 := by simp [eq,val]
    have nnc := val_nonneg nn Sᶜ
    change val w Sᶜ < val w L at bad
    linarith
  have ntL : nontriv L := ⟨lne,⟨g,by simp [pp]⟩⟩
  rcases orient L ntL with ha|ha
  · have oo := opt L ha
    by_cases pos : 0 < w g
    · dsimp [gap] at oo; linarith
    · have z : w g = 0 := le_antisymm (le_of_not_gt pos) (nn g)
      have same : gap L = gap S := by dsimp [gap]; linarith
      have le := hcard L (Finset.mem_filter.mpr ⟨ha,same.trans es.2⟩)
      exact (Nat.not_lt_of_ge le) (Finset.card_erase_lt_of_mem hg)
  · have oo := opt Lᶜ ha
    simp only [gap,compl_compl] at oo
    change val w Sᶜ < val w L at bad
    linarith

def efx (u v : G → ℝ) (S : Finset G) := accepts u S ∧ accepts v Sᶜ

theorem two (u v : G → ℝ) (un : ∀ g, 0 ≤ u g) (vn : ∀ g, 0 ≤ v g)
    {x y : G} (xy : x ≠ y) :
    ∃ S T : Finset G, S ≠ T ∧ nontriv S ∧ nontriv T ∧ efx u v S ∧ efx u v T := by
  obtain ⟨P,np,bu⟩ := balanced u un xy
  obtain ⟨Q,nq,bv⟩ := balanced v vn xy
  have flip (S : Finset G) (h : nontriv S) : nontriv Sᶜ := ⟨h.2,by simpa using h.1⟩
  have different (S : Finset G) (h : nontriv S) : S ≠ Sᶜ := by
    obtain ⟨g,hg⟩ := h.1
    intro eq
    have n : g ∉ S := Finset.mem_compl.mp (eq ▸ hg : g ∈ Sᶜ)
    exact n hg
  have cv (R : Finset G) : accepts v R ∨ accepts v Rᶜ := by
    rcases le_total (val v Rᶜ) (val v R) with a|a
    · exact Or.inl (accepts_rich vn a)
    · exact Or.inr (accepts_rich vn (by simpa using a))
  have cu (R : Finset G) : accepts u R ∨ accepts u Rᶜ := by
    rcases le_total (val u Rᶜ) (val u R) with a|a
    · exact Or.inl (accepts_rich un a)
    · exact Or.inr (accepts_rich un (by simpa using a))
  by_cases b : both v P
  · exact ⟨P,Pᶜ,different _ np,np,flip _ np,⟨bu.1,b.2⟩,⟨bu.2,by simpa using b.1⟩⟩
  have pq : P ≠ Q := fun eq => b (eq ▸ bv)
  have pcq : Pᶜ ≠ Q := by
    intro eq
    have bq : both v Pᶜ := eq ▸ bv
    exact b ⟨by simpa using bq.2,bq.1⟩
  have pQc : P ≠ Qᶜ := by
    intro eq
    exact pcq (by simp [eq])
  have pcQc : Pᶜ ≠ Qᶜ := by simpa using pq
  rcases cv P with vp|vp <;> rcases cu Q with uq|uq
  · exact ⟨Pᶜ,Q,pcq,flip _ np,nq,⟨bu.2,by simpa using vp⟩,⟨uq,bv.2⟩⟩
  · exact ⟨Pᶜ,Qᶜ,pcQc,flip _ np,flip _ nq,⟨bu.2,by simpa using vp⟩,⟨uq,by simpa using bv.1⟩⟩
  · exact ⟨P,Q,pq,np,nq,⟨bu.1,vp⟩,⟨uq,bv.2⟩⟩
  · exact ⟨P,Qᶜ,pQc,np,flip _ nq,⟨bu.1,vp⟩,⟨uq,by simpa using bv.1⟩⟩

end ValuationTools.TwoCuts
