import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace AllocationTheory.ManyCrossing
open Finset
variable {G : Type*} [DecidableEq G]

def cash (w : G → ℝ) (P : Finset G) : ℝ := ∑ g ∈ P, w g

def Pays (w : G → ℝ) (P Q : Finset G) : Prop :=
  ∀ g ∈ Q, cash w (Q.erase g) ≤ cash w P

structure CrossFamily (S : Finset G) (old : Finset (Finset G × Finset G))
    (D E : Finset G) : Prop where
  separate : Disjoint D E
  full : D ∪ E = S
  meets : ∀ T ∈ old, (D ∩ T.1).Nonempty ∧ (D ∩ T.2).Nonempty ∧
                    (E ∩ T.1).Nonempty ∧ (E ∩ T.2).Nonempty

theorem CrossFamily.swap {S D E : Finset G} {old : Finset (Finset G × Finset G)}
    (c : CrossFamily S old D E) : CrossFamily S old E D := by
  refine ⟨c.separate.symm, (union_comm E D).trans c.full, ?_⟩
  intro T hT
  obtain ⟨dx,dy,ex,ey⟩ := c.meets T hT
  exact ⟨ex,ey,dx,dy⟩

omit [DecidableEq G] in
private theorem cash_mono (w : G → ℝ) (hn : ∀ g, 0 ≤ w g)
    {A B : Finset G} (h : A ⊆ B) : cash w A ≤ cash w B :=
  sum_le_sum_of_subset_of_nonneg h (fun g _ _ => hn g)

private theorem surviving_half (w : G → ℝ) (hn : ∀ g, 0 ≤ w g)
    {S D E X Y : Finset G} {H : ℝ} {g : G}
    (separate : Disjoint D E) (full : D ∪ E = S) (cover : X ∪ Y = S)
    (ey : (E ∩ Y).Nonempty)
    (oldHeads : ∀ y ∈ Y, cash w (Y.erase y) ≤ H)
    (price : H < cash w E) (veto : cash w E < cash w (D.erase g)) :
    (D.erase g ∩ X).Nonempty := by
  by_contra no
  obtain ⟨y,hy⟩ := ey
  have he := (mem_inter.mp hy).1
  have hY := (mem_inter.mp hy).2
  have sub : D.erase g ⊆ Y.erase y := by
    intro t ht
    have d := (mem_erase.mp ht).2
    have st : t ∈ S := full ▸ mem_union_left _ d
    have ux : t ∈ X ∪ Y := cover.symm ▸ st
    have yy := (mem_union.mp ux).resolve_left
      (fun tx => no ⟨t,mem_inter.mpr ⟨ht,tx⟩⟩)
    have ne : t ≠ y := by
      intro eq; subst t
      exact disjoint_left.mp separate d he
    exact mem_erase.mpr ⟨ne,yy⟩
  exact (not_lt_of_ge ((cash_mono w hn sub).trans (oldHeads y hY)))
    (price.trans veto)

private theorem transfer (w : G → ℝ) (hn : ∀ g, 0 ≤ w g)
    {S D E : Finset G} {old : Finset (Finset G × Finset G)} {H : ℝ} {g : G}
    (c : CrossFamily S old D E) (hg : g ∈ D)
    (cover : ∀ T ∈ old, T.1 ∪ T.2 = S)
    (heads : ∀ T ∈ old, (∀ t ∈ T.1, cash w (T.1.erase t) ≤ H) ∧
                       (∀ t ∈ T.2, cash w (T.2.erase t) ≤ H))
    (price : H < cash w E) (veto : cash w E < cash w (D.erase g)) :
    CrossFamily S old (D.erase g) (insert g E) := by
  refine ⟨?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro t hd he
    rcases mem_insert.mp he with ne | en
    · exact (mem_erase.mp hd).1 ne
    · exact disjoint_left.mp c.separate (mem_erase.mp hd).2 en
  · rw [←c.full]
    ext t
    by_cases h : t=g
    · subst t; simp [hg]
    · simp [h]
  · intro T hT
    obtain ⟨_,_,ex,ey⟩ := c.meets T hT
    have dx' := surviving_half w hn c.separate c.full (cover T hT)
      ey (heads T hT).2 price veto
    have dy' := surviving_half w hn c.separate c.full
      ((union_comm T.2 T.1).trans (cover T hT))
      ex (heads T hT).1 price veto
    obtain ⟨x,hx⟩ := ex
    obtain ⟨y,hy⟩ := ey
    exact ⟨dx',dy',
      ⟨x,mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩⟩,
      ⟨y,mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hy).1,(mem_inter.mp hy).2⟩⟩⟩

private theorem pays_of_maximum (w : G → ℝ) (pos : ∀ g, 0 < w g)
    {S D E : Finset G} {old : Finset (Finset G × Finset G)} {H : ℝ}
    (c : CrossFamily S old D E)
    (cover : ∀ T ∈ old, T.1 ∪ T.2 = S)
    (heads : ∀ T ∈ old, (∀ t ∈ T.1, cash w (T.1.erase t) ≤ H) ∧
                       (∀ t ∈ T.2, cash w (T.2.erase t) ≤ H))
    (price : H < cash w E)
    (max : ∀ U V, CrossFamily S old U V →
      min (cash w U) (cash w V) ≤ min (cash w D) (cash w E)) :
    Pays w E D := by
  intro g hg
  by_contra no
  have veto : cash w E < cash w (D.erase g) := lt_of_not_ge no
  have moved := transfer w (fun t => (pos t).le) c hg cover heads price veto
  have ng : g ∉ E := fun he => disjoint_left.mp c.separate hg he
  have grows : cash w E < cash w (insert g E) := by
    simp only [cash,sum_insert ng]
    linarith [pos g]
  exact (not_lt_of_ge (max _ _ moved))
    ((min_le_right (cash w D) (cash w E)).trans_lt (lt_min veto grows))

theorem balance (w : G → ℝ) (pos : ∀ g, 0 < w g)
    (S D E : Finset G) (old : Finset (Finset G × Finset G))
    (c : CrossFamily S old D E) (H : ℝ)
    (d₀ : H < cash w D) (e₀ : H < cash w E)
    (cover : ∀ T ∈ old, T.1 ∪ T.2 = S)
    (heads : ∀ T ∈ old, (∀ t ∈ T.1, cash w (T.1.erase t) ≤ H) ∧
                       (∀ t ∈ T.2, cash w (T.2.erase t) ≤ H)) :
    ∃ U V, CrossFamily S old U V ∧ H < cash w U ∧ H < cash w V ∧
            Pays w U V ∧ Pays w V U := by
  classical
  let C := (S.powerset ×ˢ S.powerset).filter
    (fun p : Finset G × Finset G => CrossFamily S old p.1 p.2)
  have memC (U V : Finset G) : (U,V) ∈ C ↔ CrossFamily S old U V := by
    simp only [C,mem_filter,mem_product,mem_powerset]
    refine ⟨fun h => h.2,fun cross => ⟨?_,cross⟩⟩
    constructor
    · intro g hg
      rw [←cross.full]
      exact mem_union_left V hg
    · intro g hg
      rw [←cross.full]
      exact mem_union_right U hg
  obtain ⟨⟨U,V⟩,hmem,hmax⟩ := exists_max_image C
    (fun p => min (cash w p.1) (cash w p.2)) ⟨(D,E),(memC D E).mpr c⟩
  have good := (memC U V).mp hmem
  have bound : H < min (cash w U) (cash w V) :=
    (lt_min d₀ e₀).trans_le (hmax _ ((memC D E).mpr c))
  have u₀ := lt_min_iff.mp bound |>.1
  have v₀ := lt_min_iff.mp bound |>.2
  refine ⟨U,V,good,u₀,v₀,?_,?_⟩
  · apply pays_of_maximum w pos good.swap cover heads u₀
    intro D' E' c'
    rw [min_comm (cash w V) (cash w U)]
    exact hmax _ ((memC D' E').mpr c')
  · exact pays_of_maximum w pos good cover heads v₀
      (fun D' E' c' => hmax _ ((memC D' E').mpr c'))

theorem divide_choose (a b : G → ℝ) (apos : ∀ g, 0 < a g)
    (bn : ∀ g, 0 ≤ b g) (S D E : Finset G)
    (old : Finset (Finset G × Finset G)) (c : CrossFamily S old D E)
    (H fb : ℝ) (d₀ : H < cash a D) (e₀ : H < cash a E)
    (cover : ∀ T ∈ old, T.1 ∪ T.2 = S)
    (heads : ∀ T ∈ old, (∀ t ∈ T.1, cash a (T.1.erase t) ≤ H) ∧
                       (∀ t ∈ T.2, cash a (T.2.erase t) ≤ H))
    (chooserWhole : fb + fb ≤ cash b S) :
    ∃ U V, CrossFamily S old U V ∧ H < cash a U ∧ H < cash a V ∧
            fb ≤ cash b V ∧ Pays a U V ∧ Pays b V U := by
  obtain ⟨U,V,good,u₀,v₀,p,q⟩ := balance a apos S D E old c H d₀ e₀ cover heads
  have total : cash b S = cash b U + cash b V := by
    rw [←good.full]
    exact sum_union good.separate
  have buys (A B : Finset G) (fullPrice : cash b B ≤ cash b A) :
      Pays b A B := fun g _ => (cash_mono b bn (erase_subset g B)).trans fullPrice
  by_cases le : cash b U ≤ cash b V
  · exact ⟨U,V,good,u₀,v₀,by linarith, p,buys V U le⟩
  · have ge : cash b V ≤ cash b U := le_of_lt (lt_of_not_ge le)
    exact ⟨V,U,good.swap,v₀,u₀,by linarith,q,buys U V ge⟩

theorem CrossFamily.no_old_containment {S D E : Finset G}
    {old : Finset (Finset G × Finset G)} (c : CrossFamily S old D E)
    (T : Finset G × Finset G) (hT : T ∈ old) :
    ¬ T.1 ⊆ D ∧ ¬ T.1 ⊆ E ∧ ¬ T.2 ⊆ D ∧ ¬ T.2 ⊆ E := by
  obtain ⟨dx,dy,ex,ey⟩ := c.meets T hT
  constructor
  · intro sub
    obtain ⟨g,hg⟩ := ex
    exact disjoint_left.mp c.separate (sub (mem_inter.mp hg).2) (mem_inter.mp hg).1
  constructor
  · intro sub
    obtain ⟨g,hg⟩ := dx
    exact disjoint_left.mp c.separate (mem_inter.mp hg).1 (sub (mem_inter.mp hg).2)
  constructor
  · intro sub
    obtain ⟨g,hg⟩ := ey
    exact disjoint_left.mp c.separate (sub (mem_inter.mp hg).2) (mem_inter.mp hg).1
  · intro sub
    obtain ⟨g,hg⟩ := dy
    exact disjoint_left.mp c.separate (mem_inter.mp hg).1 (sub (mem_inter.mp hg).2)

theorem divide_choose_of_paid_split (a b : G → ℝ) (apos : ∀ g, 0 < a g)
    (bn : ∀ g, 0 ≤ b g) (S D E L R : Finset G)
    (old : Finset (Finset G × Finset G)) (c : CrossFamily S old D E)
    (H fb : ℝ) (d₀ : H < cash a D) (e₀ : H < cash a E)
    (cover : ∀ T ∈ old, T.1 ∪ T.2 = S)
    (heads : ∀ T ∈ old, (∀ t ∈ T.1, cash a (T.1.erase t) ≤ H) ∧
                       (∀ t ∈ T.2, cash a (T.2.erase t) ≤ H))
    (lr : Disjoint L R) (parts : L ∪ R = S)
    (payL : fb ≤ cash b L) (payR : fb ≤ cash b R) :
    ∃ U V, CrossFamily S old U V ∧ H < cash a U ∧ H < cash a V ∧
            fb ≤ cash b V ∧ Pays a U V ∧ Pays b V U := by
  have cred : fb+fb ≤ cash b S := by
    rw [←parts,show cash b (L∪R)=cash b L+cash b R from sum_union lr]
    exact add_le_add payL payR
  exact divide_choose a b apos bn S D E old c H fb d₀ e₀ cover heads cred

end AllocationTheory.ManyCrossing
