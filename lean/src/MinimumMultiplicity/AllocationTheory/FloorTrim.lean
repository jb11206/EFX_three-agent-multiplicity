import MinimumMultiplicity.AllocationTheory.CrossingScalar

namespace AllocationTheory.FloorTrim
open Finset
open AllocationTheory.CrossingScalar (cash Pays)
variable {G : Type*} [DecidableEq G]

structure Cut (W F D E : Finset G) : Prop where
  fd : Disjoint F D
  fe : Disjoint F E
  de : Disjoint D E
  full : F ∪ D ∪ E = W

omit [DecidableEq G] in
private theorem mono (w : G → ℝ) (nn : ∀ x, 0 ≤ w x)
    {P Q : Finset G} (sub : P ⊆ Q) : cash w P ≤ cash w Q :=
  sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => nn x)

private theorem repartition {W F D E K : Finset G} (c : Cut W F D E)
    (kd : K ⊆ D) : Cut W F K (E ∪ (D \ K)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact c.fd.mono_right kd
  · exact disjoint_union_right.mpr ⟨c.fe,c.fd.mono_right sdiff_subset⟩
  · refine disjoint_union_right.mpr ⟨c.de.mono_left kd,disjoint_left.mpr ?_⟩
    intro g gk gr
    exact (mem_sdiff.mp gr).2 gk
  · rw [←c.full]
    ext g
    simp only [mem_union,mem_sdiff]
    have k := @kd g
    tauto

private theorem step {W F K R : Finset G} {x : G}
    (c : Cut W F K R) (xr : x ∈ R) : Cut W (insert x F) K (R.erase x) := by
  refine ⟨?_, ?_, c.de.mono_right (erase_subset _ _), ?_⟩
  · refine disjoint_left.mpr ?_
    intro g gf gk
    rcases mem_insert.mp gf with h | h
    · subst g; exact disjoint_left.mp c.de gk xr
    · exact disjoint_left.mp c.fd h gk
  · refine disjoint_left.mpr ?_
    intro g gf gr
    rcases mem_insert.mp gf with h | h
    · exact (mem_erase.mp gr).1 h
    · exact disjoint_left.mp c.fe h (mem_erase.mp gr).2
  · rw [←c.full]
    ext g
    by_cases gx : g=x
    · subst g; simp [xr]
    · simp [gx]

theorem trim (a j : G → ℝ) (pa : ∀ x, 0<a x) (jn : ∀ x, 0≤j x)
    (W F D E : Finset G) (b : ℝ) (c : Cut W F D E)
    (fb : cash a F=b) (db : b<cash a D)
    (upper : ∀ W0 W1 W2, Cut W W0 W1 W2 →
      cash a W0≤b ∨ cash a W1≤b ∨ cash a W2≤b)
    (jF : Pays j E F) (jD : Pays j E D) :
    ∃ K R, K⊆D ∧ Cut W F K R ∧ b<cash a K ∧
      Pays a F K ∧ Pays a F R ∧ Pays a K F ∧ Pays a K R ∧
      Pays j R F ∧ Pays j R K := by
  classical
  let picks := D.powerset.filter (fun K => b<cash a K)
  have dmem : D ∈ picks := by simp [picks,db]
  obtain ⟨K,km,small⟩ := exists_min_image picks card ⟨D,dmem⟩
  have kprop : K⊆D ∧ b<cash a K := by simpa [picks] using km
  have kh : ∀ x∈K, cash a (K.erase x)≤b := by
    intro x xk
    by_contra! high
    have em : K.erase x ∈ picks := by
      exact mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans kprop.1),high⟩
    exact (Nat.not_le_of_lt (card_erase_lt_of_mem xk)) (small _ em)
  let R := E ∪ (D \ K)
  have cut : Cut W F K R := repartition c kprop.1
  have rh : ∀ x∈R, cash a (R.erase x)≤b := by
    intro x xr
    by_contra! high
    have nf : x ∉ F := fun xf => disjoint_left.mp cut.fe xf xr
    have grow : b<cash a (insert x F) := by
      simp only [cash, sum_insert nf]
      change (∑ g ∈ F, a g)=b at fb
      linarith [pa x]
    rcases upper (insert x F) K (R.erase x) (step cut xr) with f | k | r
    · exact (not_lt_of_ge f) grow
    · exact (not_lt_of_ge k) kprop.2
    · exact (not_lt_of_ge r) high
  have er : E ⊆ R := subset_union_left
  have an : ∀ x, 0≤a x := fun x => (pa x).le
  refine ⟨K,R,kprop.1,cut,kprop.2,?_,?_,?_,?_,?_,?_⟩
  · intro x xk; rw [fb]; exact kh x xk
  · intro x xr; rw [fb]; exact rh x xr
  · intro x _
    exact (mono a an (erase_subset x F)).trans (fb.trans_le kprop.2.le)
  · intro x xr; exact (rh x xr).trans kprop.2.le
  · intro x xf; exact (jF x xf).trans (mono j jn er)
  · intro x xk
    have sub : K.erase x ⊆ D.erase x := by
      intro g hg; obtain ⟨one,two⟩ := mem_erase.mp hg
      exact mem_erase.mpr ⟨one,kprop.1 two⟩
    exact (mono j jn sub).trans ((jD x (kprop.1 xk)).trans (mono j jn er))

end AllocationTheory.FloorTrim
