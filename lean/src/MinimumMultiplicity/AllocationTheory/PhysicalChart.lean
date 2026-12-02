import MinimumMultiplicity.AllocationTheory.FavouritePeel
namespace AllocationTheory.PhysicalChart
open Finset ValuationTools.FiniteRepricing

variable {A G H : Type} [Fintype A] [Fintype G] [Fintype H] [DecidableEq A] [DecidableEq G] [DecidableEq H]
def pull (e : G ≃ H) (v : A → H → ℝ) : A → G → ℝ := fun i g => v i (e g)
def push (e : G ≃ H) (X : G → A) : H → A := fun h => X (e.symm h)
theorem push_inj (e : G ≃ H) : Function.Injective (@push A G H e) := by
  intro X Y eq;funext g
  simpa only [push,Equiv.symm_apply_apply] using congrFun eq (e g)
theorem packets (e : G ≃ H) (X : G → A) (i : A) :
    (packet X i).map e.toEmbedding=packet (push e X) i := by
  ext z; simp only [FavouritePeel.mem_packet_owner,Finset.mem_map,Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨a,m,rfl⟩;simpa [push] using m
  · intro m;exact ⟨e.symm z,m,e.apply_symm_apply _⟩
theorem bills (e : G ≃ H) (v : A → H → ℝ) (i : A) (S : Finset G) :
     payment v i (S.map e.toEmbedding)=payment (pull e v) i S := by
  simp [payment,ValuationTools.TwoCuts.val,pull]
theorem push_fair (e : G ≃ H) (v : A → H → ℝ) (X : G → A) (h : Fair (pull e v) X) :
    Fair v (push e X) := by
  intro i j ne g hg
  rw [←packets] at hg
  obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp hg
  rw [←packets,←packets,←Finset.map_erase,bills,bills]
  exact h i j ne s hs

theorem chart9 (h : Fin 3 ↪ Fin 9) :
    ∃ e : (Fin 6 ⊕ Fin 3) ≃ Fin 9, ∀ i, e (.inr i)=h i := by
  classical
  let M := (univ : Finset (Fin 3)).map h
  have c : M.card=3 := by simp [M]
  have rc : Mᶜ.card=6 := by rw [Finset.card_compl,c];decide
  let b : Fin 6 ≃ ↑(Mᶜ) := Fintype.equivOfCardEq (by simpa only [Fintype.card_fin,Fintype.card_coe] using rc.symm)
  let f : Fin 6 ⊕ Fin 3 → Fin 9 := Sum.elim (fun g => (b g).1) h
  have tagmem (i) : h i∈M := Finset.mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have nong (g) : (b g).1∉M := Finset.mem_compl.mp (b g).2
  have inj : Function.Injective f := by
    intro x y eq
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        exact congrArg Sum.inl (b.injective (Subtype.ext eq))
      | inr y =>
        exact False.elim (nong x ((show (b x).val=h y from eq) ▸ tagmem y))
    | inr x =>
      cases y with
      | inl y =>
        exact False.elim (nong y ((show h x=(b y).val from eq) ▸ tagmem x))
      | inr y =>exact congrArg Sum.inr (h.injective eq)
  have sur : Function.Surjective f := by
    intro z;by_cases mem : z∈M
    · obtain ⟨i,_,q⟩ := Finset.mem_map.mp mem;exact ⟨.inr i,q⟩
    · let v : ↑(Mᶜ) := ⟨z,Finset.mem_compl.mpr mem⟩
      refine ⟨.inl (b.symm v),?_⟩
      change (b (b.symm v)).val=z
      rw [Equiv.apply_symm_apply]
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,fun _ => rfl⟩

end AllocationTheory.PhysicalChart
