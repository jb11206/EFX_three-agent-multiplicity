import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace AllocationTheory.CrossingScalar
open Finset
variable {G : Type*} [DecidableEq G]

def cash (w : G → ℝ) (P : Finset G) : ℝ := ∑ g ∈ P, w g

def Pays (w : G → ℝ) (P Q : Finset G) : Prop :=
  ∀ g ∈ Q, cash w (Q.erase g) ≤ cash w P

structure Cross (X Y D E : Finset G) : Prop where
  separate : Disjoint D E
  full : D ∪ E = X ∪ Y
  dx : (D ∩ X).Nonempty
  dy : (D ∩ Y).Nonempty
  ex : (E ∩ X).Nonempty
  ey : (E ∩ Y).Nonempty

theorem Cross.swap {X Y D E : Finset G} (c : Cross X Y D E) : Cross X Y E D :=
  ⟨c.separate.symm, (union_comm E D).trans c.full, c.ex, c.ey, c.dx, c.dy⟩

omit [DecidableEq G] in
private theorem mono (w : G → ℝ) (pos : ∀ g, 0 < w g)
    {P Q : Finset G} (inc : P ⊆ Q) : cash w P ≤ cash w Q :=
  sum_le_sum_of_subset_of_nonneg inc (fun g _ _ => (pos g).le)

private theorem transfer (w : G → ℝ) (pos : ∀ g, 0 < w g)
    {X Y D E : Finset G} {H : ℝ}
    (hX : ∀ x ∈ X, cash w (X.erase x) ≤ H)
    (hY : ∀ y ∈ Y, cash w (Y.erase y) ≤ H)
    (c : Cross X Y D E) (e0 : H < cash w E)
    {g : G} (hg : g ∈ D) (bad : cash w E < cash w (D.erase g)) :
    Cross X Y (D.erase g) (insert g E) := by
  have dx' : (D.erase g ∩ X).Nonempty := by
    by_contra no
    obtain ⟨y, hy⟩ := c.ey
    have yy := mem_inter.mp hy
    have sub : D.erase g ⊆ Y.erase y := by
      intro p hp
      have pd := (mem_erase.mp hp).2
      have pu : p ∈ X ∪ Y := by rw [←c.full]; exact mem_union_left _ pd
      have py : p ∈ Y := (mem_union.mp pu).resolve_left (fun px => no ⟨p, mem_inter.mpr ⟨hp, px⟩⟩)
      have nep : p ≠ y := by
        intro e; subst p; exact disjoint_left.mp c.separate pd yy.1
      exact mem_erase.mpr ⟨nep, py⟩
    exact (not_lt_of_ge ((mono w pos sub).trans (hY y yy.2))) (e0.trans bad)
  have dy' : (D.erase g ∩ Y).Nonempty := by
    by_contra no
    obtain ⟨x, hx⟩ := c.ex
    have xx := mem_inter.mp hx
    have sub : D.erase g ⊆ X.erase x := by
      intro p hp
      have pd := (mem_erase.mp hp).2
      have pu : p ∈ X ∪ Y := by rw [←c.full]; exact mem_union_left _ pd
      have px : p ∈ X := (mem_union.mp pu).resolve_right (fun py => no ⟨p, mem_inter.mpr ⟨hp, py⟩⟩)
      have nep : p ≠ x := by
        intro e; subst p; exact disjoint_left.mp c.separate pd xx.1
      exact mem_erase.mpr ⟨nep, px⟩
    exact (not_lt_of_ge ((mono w pos sub).trans (hX x xx.2))) (e0.trans bad)
  refine ⟨?_, ?_, dx', dy', ?_, ?_⟩
  · refine disjoint_left.mpr ?_
    intro p hp he
    rcases mem_insert.mp he with e | he
    · exact (mem_erase.mp hp).1 e
    · exact disjoint_left.mp c.separate (mem_erase.mp hp).2 he
  · rw [← c.full]
    ext p
    by_cases e : p = g
    · subst p; simp [hg]
    · simp [e]
  · obtain ⟨x,hx⟩ := c.ex
    exact ⟨x,mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩⟩
  · obtain ⟨y,hy⟩ := c.ey
    exact ⟨y,mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hy).1,(mem_inter.mp hy).2⟩⟩

private theorem pays_of_optimal (w : G → ℝ) (pos : ∀ g, 0 < w g)
    {X Y D E : Finset G} {H : ℝ}
    (hX : ∀ x ∈ X, cash w (X.erase x) ≤ H)
    (hY : ∀ y ∈ Y, cash w (Y.erase y) ≤ H)
    (c : Cross X Y D E) (e0 : H < cash w E)
    (opt : ∀ U V, Cross X Y U V →
      min (cash w U) (cash w V) ≤ min (cash w D) (cash w E)) :
    Pays w E D := by
  intro g hg
  by_contra! bad
  have ng : g ∉ E := fun he => disjoint_left.mp c.separate hg he
  have moved := transfer w pos hX hY c e0 hg bad
  have b1 : cash w E < cash w (insert g E) := by
    simp only [cash, sum_insert ng]
    linarith [pos g]
  exact (not_lt_of_ge (opt _ _ moved))
    ((min_le_right (cash w D) (cash w E)).trans_lt (lt_min bad b1))

theorem balance (w : G → ℝ) (pos : ∀ g, 0 < w g)
    (X Y D E : Finset G) (c : Cross X Y D E) (H : ℝ)
    (d0 : H < cash w D) (e0 : H < cash w E)
    (hX : ∀ x ∈ X, cash w (X.erase x) ≤ H)
    (hY : ∀ y ∈ Y, cash w (Y.erase y) ≤ H) :
    ∃ U V, Cross X Y U V ∧ H < cash w U ∧ H < cash w V ∧
      Pays w U V ∧ Pays w V U := by
  classical
  let W := X ∪ Y
  let C := (W.powerset ×ˢ W.powerset).filter (fun t : Finset G × Finset G => Cross X Y t.1 t.2)
  have memC (T Z : Finset G) : (T,Z) ∈ C ↔ Cross X Y T Z := by
    simp only [C,mem_filter,mem_product,mem_powerset]
    refine ⟨fun hh => hh.2, fun hh => ⟨?_,hh⟩⟩
    refine ⟨?_,?_⟩
    · intro x hx; change x ∈ X ∪ Y; rw [←hh.full]; exact mem_union_left _ hx
    · intro x hx; change x ∈ X ∪ Y; rw [←hh.full]; exact mem_union_right _ hx
  obtain ⟨⟨U,V⟩, hm, hbest⟩ := exists_max_image C
    (fun t => min (cash w t.1) (cash w t.2)) ⟨(D,E),(memC _ _).mpr c⟩
  have cx := (memC _ _).mp hm
  have b : min (cash w D) (cash w E) ≤ min (cash w U) (cash w V) :=
    hbest _ ((memC _ _).mpr c)
  have u0 := ((lt_min d0 e0).trans_le b).trans_le (min_le_left _ _)
  have v0 := ((lt_min d0 e0).trans_le b).trans_le (min_le_right _ _)
  refine ⟨U,V,cx,u0,v0,?_,?_⟩
  · apply pays_of_optimal w pos hX hY cx.swap u0
    intro J K cjk
    rw [min_comm (cash w V) (cash w U)]
    exact hbest _ ((memC _ _).mpr cjk)
  · exact pays_of_optimal w pos hX hY cx v0 (fun J K cjk => hbest _ ((memC _ _).mpr cjk))

theorem divideChoose (a b : G → ℝ) (apos : ∀ g, 0 < a g) (bn : ∀ g, 0 ≤ b g)
    (X Y D E : Finset G) (c : Cross X Y D E) (H fb : ℝ)
    (d0 : H < cash a D) (e0 : H < cash a E)
    (hX : ∀ x ∈ X, cash a (X.erase x) ≤ H)
    (hY : ∀ y ∈ Y, cash a (Y.erase y) ≤ H)
    (chooserStock : fb + fb ≤ cash b (X ∪ Y)) :
    ∃ U V, Cross X Y U V ∧ H < cash a U ∧ H < cash a V ∧ fb ≤ cash b V ∧
      Pays a U V ∧ Pays b V U := by
  obtain ⟨U,V,cx,cu,cv,p,q⟩ := balance a apos X Y D E c H d0 e0 hX hY
  have total : cash b (X ∪ Y) = cash b U + cash b V := by
    rw [←cx.full]
    exact sum_union cx.separate
  have pays (P Q : Finset G) (h : cash b Q ≤ cash b P) : Pays b P Q :=
    fun g _ => (sum_le_sum_of_subset_of_nonneg (erase_subset g Q) (fun x _ _ => bn x)).trans h
  rcases le_total (cash b U) (cash b V) with hb | hb
  · have fw : fb ≤ cash b V := by linarith [chooserStock, total]
    exact ⟨U,V,cx,cu,cv,fw,p,pays V U hb⟩
  · have fw : fb ≤ cash b U := by linarith [chooserStock, total]
    exact ⟨V,U,cx.swap,cv,cu,fw,q,pays U V hb⟩

theorem exchangeStart (w : G → ℝ) (X Y : Finset G) (d : Disjoint X Y)
    (x y : G) (hx : x ∈ X) (hy : y ∈ Y)
    (nx : (X.erase x).Nonempty) (ny : (Y.erase y).Nonempty) (H : ℝ)
    (p : H < cash w (X.erase x) + w y) (q : H < cash w (Y.erase y) + w x) :
    ∃ U V, Cross X Y U V ∧ H < cash w U ∧ H < cash w V := by
  let U := insert y (X.erase x)
  let V := insert x (Y.erase y)
  have hxY : x ∉ Y := fun h => disjoint_left.mp d hx h
  have hyX : y ∉ X := fun h => disjoint_left.mp d h hy
  have nxy : x ≠ y := fun h => hxY (h ▸ hy)
  have dUV : Disjoint U V := by
    refine disjoint_left.mpr ?_
    intro g gu gv
    rcases mem_insert.mp gu with rfl | gu
    · rcases mem_insert.mp gv with e | gv
      · exact nxy e.symm
      · exact (mem_erase.mp gv).1 rfl
    · rcases mem_insert.mp gv with rfl | gv
      · exact (mem_erase.mp gu).1 rfl
      · exact disjoint_left.mp d (mem_erase.mp gu).2 (mem_erase.mp gv).2
  have eu : U ∪ V = X ∪ Y := by
    ext g
    by_cases e : g = x
    · subst g; simp [U,V,hx]
    · by_cases f : g = y
      · subst g; simp [U,V,hy]
      · simp [U,V,e,f]
  have cross : Cross X Y U V := by
    refine ⟨dUV,eu,?_,?_,?_,?_⟩
    · obtain ⟨g,hg⟩ := nx
      exact ⟨g,mem_inter.mpr ⟨mem_insert_of_mem hg,(mem_erase.mp hg).2⟩⟩
    · exact ⟨y,mem_inter.mpr ⟨mem_insert_self _ _,hy⟩⟩
    · exact ⟨x,mem_inter.mpr ⟨mem_insert_self _ _,hx⟩⟩
    · obtain ⟨g,hg⟩ := ny
      exact ⟨g,mem_inter.mpr ⟨mem_insert_of_mem hg,(mem_erase.mp hg).2⟩⟩
  have ny' : y ∉ X.erase x := fun h => hyX (mem_erase.mp h).2
  have nx' : x ∉ Y.erase y := fun h => hxY (mem_erase.mp h).2
  have uf : cash w U = cash w (X.erase x) + w y := by
    rw [show U = insert y (X.erase x) from rfl]
    simp only [cash, sum_insert ny', add_comm]
  have vf : cash w V = cash w (Y.erase y) + w x := by
    rw [show V = insert x (Y.erase y) from rfl]
    simp only [cash, sum_insert nx', add_comm]
  exact ⟨U,V,cross,uf ▸ p,vf ▸ q⟩

end AllocationTheory.CrossingScalar
