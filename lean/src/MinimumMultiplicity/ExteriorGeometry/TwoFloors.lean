import MinimumMultiplicity.AllocationTheory.DividerTicket

namespace AllocationTheory.TwoRow
open Finset
variable {G : Type*} [DecidableEq G]
def RawFloor (w : G→ℝ) (S : Finset G) (f : ℝ) :=
  ∃ D⊆S,D.Nonempty ∧ (S\D).Nonempty ∧ f≤cash w D ∧ f≤cash w (S\D)
structure ScalarFloor (w : G→ℝ) (f:ℝ) (D E : Finset G) : Prop where
  d : f≤cash w D
  e : f≤cash w E
  acceptsD : Pays w D E
  acceptsE : Pays w E D
structure PaidFloors (a b : G→ℝ) (p q:ℝ) (S U : Finset G) : Prop where
  sub : U⊆S
  nonempty : U.Nonempty
  otherNonempty : (S\U).Nonempty
  first : p≤cash a U
  second : q≤cash b (S\U)
  grants1 : Pays a U (S\U)
  grants2 : Pays b (S\U) U

private theorem complement_twice {S D : Finset G} (h : D⊆S) : S\(S\D)=D := by
  ext g;simp only [mem_sdiff];constructor
  · intro l;by_contra no;exact l.2 ⟨l.1,no⟩
  · intro m;exact ⟨h m,fun b=>b.2 m⟩

private theorem chooser_of_raw (b : G→ℝ) (nb : ∀g,0≤b g) (S:Finset G) (q:ℝ) (h:RawFloor b S q) :
    ∀U⊆S,q≤max (cash b U) (cash b (S\U)) := by
  obtain ⟨D,s,_,_,one,two⟩:=h
  have add : cash b (S\D)+cash b D=cash b S := Finset.sum_sdiff s
  exact chooser_floor b nb S q (Or.inr (by linarith))

private theorem first_divides (a b : G→ℝ) (na : ∀g,0≤a g) (nb : ∀g,0≤b g)
    (S:Finset G) (p q:ℝ) (ha:RawFloor a S p) (hb:RawFloor b S q) :
    ∃ U,PaidFloors a b p q S U ∧ ScalarFloor a p U (S\U) := by
  obtain ⟨D,ds,dn,cn,f1,f2⟩:=ha
  obtain ⟨U,us,un,en,first,last,uv,vu⟩:=balance a na S D ds dn cn
  have d: p≤cash a U:=(le_min f1 f2).trans first
  have e: p≤cash a (S\U):=(le_min f1 f2).trans last
  have c:=chooser_of_raw b nb S q hb U us
  have pref (P Q:Finset G) (high:cash b Q≤cash b P) : Pays b P Q :=
    fun t _=>(Finset.sum_le_sum_of_subset_of_nonneg (erase_subset t Q) (fun g _ _=>nb g)).trans high
  rcases le_total (cash b U) (cash b (S\U)) with l|r
  · exact ⟨U,⟨us,un,en,d,(max_eq_right l) ▸ c,uv,pref _ _ l⟩,⟨d,e,uv,vu⟩⟩
  · let T:=S\U
    have inverse:S\T=U:=complement_twice us
    refine ⟨T,⟨sdiff_subset,en,inverse.symm ▸ un,e,?_,?_,?_⟩,?_⟩
    · rw [inverse];exact (max_eq_left r) ▸ c
    · rw [inverse];exact vu
    · rw [inverse];exact pref _ _ r
    · rw [inverse];exact ⟨e,d,vu,uv⟩

theorem two_cuts_two_floors (a b : G→ℝ) (na : ∀g,0≤a g) (nb : ∀g,0≤b g)
    (S:Finset G) (p q:ℝ) (ha:RawFloor a S p) (hb:RawFloor b S q) :
    ∃ U V:Finset G,U≠V ∧ PaidFloors a b p q S U ∧ PaidFloors a b p q S V := by
  obtain ⟨U,u,ar⟩:=first_divides a b na nb S p q ha hb
  obtain ⟨T,t,br⟩:=first_divides b a nb na S q p hb ha
  have comp : S\(S\T)=T:=complement_twice t.sub
  have v:PaidFloors a b p q S (S\T):=by
    constructor
    · exact sdiff_subset
    · exact t.otherNonempty
    · rw [comp];exact t.nonempty
    · exact t.second
    · rw [comp];exact t.first
    · rw [comp];exact t.grants2
    · rw [comp];exact t.grants1
  by_cases same:U=S\T
  · have eq : S\U=T:=same ▸ comp
    have ne:U≠T:=by
      obtain ⟨g,gg⟩:=u.nonempty
      intro dup;exact (mem_sdiff.mp (same ▸ gg)).2 (dup ▸ gg)
    refine ⟨U,T,ne,u,?_⟩
    rw [←eq];constructor
    · exact sdiff_subset
    · exact u.otherNonempty
    · rw [complement_twice u.sub];exact u.nonempty
    · exact ar.e
    · rw [complement_twice u.sub,same];exact br.e
    · rw [complement_twice u.sub];exact ar.acceptsE
    · rw [complement_twice u.sub,eq,same];exact br.acceptsE
  · exact ⟨U,S\T,same,u,v⟩
end AllocationTheory.TwoRow
