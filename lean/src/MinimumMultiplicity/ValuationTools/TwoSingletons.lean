import MinimumMultiplicity.ValuationTools.HouseMarkers
import MinimumMultiplicity.ValuationTools.HouseConeBig
import MinimumMultiplicity.ValuationTools.HouseConeSmall
namespace ValuationTools.TwoHouse
open Finset ValuationTools.TwoCuts
variable {G : Type} [Fintype G] [DecidableEq G]
theorem marked_three (a : I → G → ℝ) (nn : ∀ i g, 0 ≤ a i g) (s : Fin 4 ↪ G)
    (uv : a 0 (s 2) ≤ a 0 (s 3))
    (vt : ∀ g ∈ tailSet s, a 0 (s 3) ≤ a 0 g)
    (old : physicalEFX a (planMap (bucket s) p12000)) : PhysicalThree a := by
  obtain ⟨h,wide|small⟩ := from_actual_seed a nn s uv vt old
  · exact physical_of_threePlans (marker_mount a s) (algebraBig _ h wide)
  · exact physical_of_threePlans (marker_mount a s) (algebraSmall _ h small)

private theorem rowCases (i : I) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide

theorem two_houses_three (a : I → G → ℝ) (nn : ∀ i g, 0 ≤ a i g) (X : G → I)
    (old : physicalEFX a X) (b c : G) (one : rece X 1 = {b}) (two : rece X 2 = {c})
    (wide : 2 ≤ (rece X 0).card) : PhysicalThree a := by
  classical
  let T := rece X 0
  have tr : 2 ≤ T.card := wide
  have has : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨u,hu,ulo⟩ := exists_min_image T (a 0) has
  have n2 : (T.erase u).Nonempty := card_pos.mp (by rw [card_erase_of_mem hu];omega)
  obtain ⟨v,hv,vlo⟩ := exists_min_image (T.erase u) (a 0) n2
  obtain ⟨vu,vt⟩ := mem_erase.mp hv
  have ux := (mem_rece _ _ _).mp hu
  have vx := (mem_rece _ _ _).mp vt
  have bx : X b = 1 := (mem_rece _ _ _).mp (one ▸ mem_singleton_self b)
  have cx : X c = 2 := (mem_rece _ _ _).mp (two ▸ mem_singleton_self c)
  have bc : b ≠ c := fun e => (show X b ≠ X c by rw [bx,cx];decide) (congrArg X e)
  have bu : b ≠ u := fun e => (show X b ≠ X u by rw [bx,ux];decide) (congrArg X e)
  have bv : b ≠ v := fun e => (show X b ≠ X v by rw [bx,vx];decide) (congrArg X e)
  have cu : c ≠ u := fun e => (show X c ≠ X u by rw [cx,ux];decide) (congrArg X e)
  have cv : c ≠ v := fun e => (show X c ≠ X v by rw [cx,vx];decide) (congrArg X e)
  let f : Fin 4 → G := ![b,c,u,v]
  have inj : Function.Injective f := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [f]
  let s : Fin 4 ↪ G := ⟨f,inj⟩
  have b0 : s 0 = b := rfl
  have c1 : s 1 = c := rfl
  have u2 : s 2 = u := rfl
  have v3 : s 3 = v := rfl
  have elsewhere (g : G) (bn : g ≠ b) (cn : g ≠ c) : X g = 0 := by
    rcases rowCases (X g) with k|k|k
    · exact k
    · have h : g ∈ rece X 1 := (mem_rece _ _ _).mpr k
      exact (bn (by simpa [one] using h)).elim
    · have h : g ∈ rece X 2 := (mem_rece _ _ _).mpr k
      exact (cn (by simpa [two] using h)).elim
  have tail (g : G) (tg : g ∈ tailSet s) : a 0 v ≤ a 0 g := by
    have lab : bucket s g = 4 := (in_fibre _ _ _).mp tg
    have distinct (k : Fin 4) : g ≠ s k := by
      intro eq;subst g;rw [bucket_on] at lab;exact (by decide : ∀ k : Fin 4, k.castSucc ≠ (4 : Fin 5)) k lab
    apply vlo g (mem_erase.mpr ⟨distinct 2,(mem_rece _ _ _).mpr (elsewhere g (distinct 0) (distinct 1))⟩)
  have same : planMap (bucket s) p12000 = X := by
    funext g
    by_cases bg : g = b
    · subst g;change p12000 (bucket s b) = X b;rw [←b0,bucket_on];exact bx.symm
    by_cases cg : g = c
    · subst g;change p12000 (bucket s c) = X c;rw [←c1,bucket_on];exact cx.symm
    have no0 : bucket s g ≠ 0 := fun e => bg ((bucket_eq s g 0).mp e)
    have no1 : bucket s g ≠ 1 := fun e => cg ((bucket_eq s g 1).mp e)
    rw [elsewhere g bg cg];change p12000 (bucket s g) = 0
    generalize k : bucket s g = t at *
    fin_cases t <;> simp_all [p12000]
  apply marked_three a nn s (ulo v vt) tail
  simpa only [same] using old
end ValuationTools.TwoHouse
