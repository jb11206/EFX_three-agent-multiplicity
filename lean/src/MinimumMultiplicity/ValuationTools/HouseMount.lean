import MinimumMultiplicity.ValuationTools.HouseCone
import Mathlib.Algebra.BigOperators.Fin
namespace ValuationTools.TwoHouse
open Finset ValuationTools.TwoCuts
variable {G : Type} [Fintype G] [DecidableEq G]
def fibre (t : G → Fin 5) (k : Fin 5) : Finset G := univ.filter (fun g => t g = k)
@[simp] theorem in_fibre (t : G → Fin 5) (k : Fin 5) (g : G) : g ∈ fibre t k ↔ t g = k := by simp [fibre]
def planMap (t : G → Fin 5) (p : Plan) := fun g => p (t g)
structure Mounted (a : I → G → ℝ) (t : G → Fin 5) (w : W) : Prop where
  atom : ∀ i k, val (a i) (fibre t k) = price w i k
  head : ∀ i g, drop w i (t g) ≤ a i g
  distinguish : ∀ k : Fin 4, ∃ g, t g = k.castSucc

theorem Mounted.total {a : I → G → ℝ} {t : G → Fin 5} {w : W} (h : Mounted a t w)
    (p : Plan) (i j : I) : val (a i) (rece (planMap t p) j) = pays w i p j := by
  classical
  let hits := univ.filter (fun k : Fin 5 => p k = j)
  calc
    val (a i) (rece (planMap t p) j) = ∑ g ∈ univ.filter (fun g : G => t g ∈ hits), a i g := by
      have he : rece (planMap t p) j = univ.filter (fun g : G => t g ∈ hits) := by ext g; simp [planMap,hits]
      rw [he]; rfl
    _ = ∑ k ∈ hits, val (a i) (fibre t k) :=
      (sum_fiberwise_eq_sum_filter (univ : Finset G) hits t (a i)).symm
    _ = ∑ k ∈ hits, price w i k := by simp only [h.atom]
    _ = pays w i p j := by rw [show hits = univ.filter (fun k : Fin 5 => p k = j) from rfl,sum_filter,Fin.sum_univ_five]; rfl

theorem Mounted.lift {a : I → G → ℝ} {t : G → Fin 5} {w : W} (h : Mounted a t w)
    {p : Plan} (good : Valid w p) : physicalEFX a (planMap t p) := by
  intro i j ij g hg
  have kg : p (t g) = j := (mem_rece (planMap t p) j g).mp hg
  have tr := good i (t g) (by rw [kg]; exact Ne.symm ij)
  rw [kg,←h.total,←h.total] at tr
  have pr := h.head i g
  have er := val_erase (w := a i) hg
  linarith

theorem Mounted.ne {a : I → G → ℝ} {t : G → Fin 5} {w : W} (h : Mounted a t w)
    {p q : Plan} (diff : Diff p q) : planMap t p ≠ planMap t q := by
  obtain ⟨k,hk⟩ := diff
  obtain ⟨g,tg⟩ := h.distinguish k
  intro eq
  exact hk (by simpa [planMap,tg] using congrFun eq g)

theorem physical_of_threePlans {a : I → G → ℝ} {t : G → Fin 5} {w : W} (h : Mounted a t w)
    (law : ThreePlans w) : ∃ X Y Z : G → I, X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧
      physicalEFX a X ∧ physicalEFX a Y ∧ physicalEFX a Z := by
  obtain ⟨p,q,s,pq,ps,qs,ep,eq,es⟩ := law
  exact ⟨_,_,_,h.ne pq,h.ne ps,h.ne qs,h.lift ep,h.lift eq,h.lift es⟩
end ValuationTools.TwoHouse
