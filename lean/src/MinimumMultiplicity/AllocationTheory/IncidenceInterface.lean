import MinimumMultiplicity.AllocationTheory.CertifiedTwo
import MinimumMultiplicity.ValuationTools.EveryLargeInventory
import Mathlib.Data.Fintype.EquivFin

namespace AllocationTheory.Incidence
open Finset ValuationTools.FiniteRepricing
abbrev A := Fin 3
abbrev G := Fin 9
abbrev Owner := G → A
abbrev Market := A → G → ℝ
abbrev Chart := Owner × Owner

def cells (X Y : Owner) (ij : A×A) : Nat := Fintype.card {g // (X g,Y g)=ij}
def rowPrice (r : Equiv.Perm A) (s : Equiv.Perm G) (v : Market) : Market :=
  fun i g => v (r i) (s g)
def names (r : Equiv.Perm A) (s : Equiv.Perm G) (X : Owner) : Owner :=
  fun g => r.symm (X (s g))

theorem match_cells (P Q X Y : Owner) (r : Equiv.Perm A)
    (H : ∀ ij,cells P Q ij=cells (fun g=>r.symm (X g)) (fun g=>r.symm (Y g)) ij) :
    ∃ s : Equiv.Perm G, names r s X=P ∧ names r s Y=Q := by
  classical
  let f : G → A×A := fun g=>(P g,Q g)
  let t : G → A×A := fun g=>(r.symm (X g),r.symm (Y g))
  let p (c : A×A) : {g // f g=c} ≃ {g // t g=c} := Fintype.equivOfCardEq (H c)
  let s := Equiv.ofFiberEquiv p
  have eq (g:G) : t (s g)=f g := Equiv.ofFiberEquiv_map p g
  exact ⟨s,funext (fun g=>congrArg Prod.fst (eq g)),funext (fun g=>congrArg Prod.snd (eq g))⟩

private theorem packet_names (r : Equiv.Perm A) (s : Equiv.Perm G) (X : Owner) (i : A) :
    (packet (names r s X) i).map s.toEmbedding=packet X (r i) := by
  ext g;simp [packet,names,Equiv.symm_apply_eq]
private theorem bills (r : Equiv.Perm A) (s : Equiv.Perm G) (v : Market) (i : A) (S : Finset G) :
    payment (rowPrice r s v) i S=payment v (r i) (S.map s.toEmbedding) := by
  simp [rowPrice,payment,ValuationTools.TwoCuts.val]
theorem fair_names {v : Market} {X : Owner} (r : Equiv.Perm A) (s : Equiv.Perm G) (h : Fair v X) :
    Fair (rowPrice r s v) (names r s X) := by
  intro i j ij g hg
  have m : s g∈packet X (r j) := by
    rw [←packet_names r s X j];exact mem_map.mpr ⟨g,hg,rfl⟩
  rw [bills,bills,Finset.map_erase,packet_names,packet_names]
  exact h _ _ (r.injective.ne ij) _ m
theorem generic_names {v : Market} (r : Equiv.Perm A) (s : Equiv.Perm G) (h : Generic v) :
    Generic (rowPrice r s v) := by
  intro i S T eq;apply Finset.map_injective s.toEmbedding;apply h (r i)
  simpa only [bills] using eq
theorem count_names (r : Equiv.Perm A) (s : Equiv.Perm G) (v : Market) :
    count (rowPrice r s v)=count v := by
  classical
  have inv (X : Owner) : names r s (names r.symm s.symm X)=X := by funext g;simp [names]
  have rev (X : Owner) : names r.symm s.symm (names r s X)=X := by funext g;simp [names]
  have eq : fairMaps (rowPrice r s v)=(fairMaps v).image (names r s) := by
    ext X;constructor
    · intro h
      have fr := fair_names r.symm s.symm ((mem_filter.mp h).2)
      have vv : rowPrice r.symm s.symm (rowPrice r s v)=v := by funext i g;simp [rowPrice]
      rw [vv] at fr
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,fr⟩,inv X⟩
    · rintro h
      obtain ⟨Y,hy,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,fair_names r s (mem_filter.mp hy).2⟩
  have inj : Function.Injective (names r s) := fun X Y h =>
    (rev X).symm.trans ((congrArg (names r.symm s.symm) h).trans (rev Y))
  rw [count,eq,Finset.card_image_of_injective _ inj];rfl

theorem fair_surjective {v : Market} (hp : Positive v) {X : Owner} (ok : Fair v X) :
    Function.Surjective X := by
  classical
  have noinj : ¬Function.Injective X := by
    intro inj;have := Fintype.card_le_of_injective X inj;simp at this
  simp only [Function.Injective,not_forall] at noinj
  obtain ⟨x,y,same,xy⟩ := noinj
  intro i;by_contra! no
  have empty : packet X i=∅ := by ext g;simp [packet,no g]
  have xx : x∈packet X (X x) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have yy : y∈packet X (X x) := mem_filter.mpr ⟨mem_univ _,same.symm⟩
  have ord := ok i (X x) (no x).symm y yy
  have hh : 0<payment v i ((packet X (X x)).erase y) :=
    Finset.sum_pos (fun g _=>hp i g) ⟨x,mem_erase.mpr ⟨xy,xx⟩⟩
  rw [empty] at ord
  exact (not_lt_of_ge ord) (by simpa [payment,ValuationTools.TwoCuts.val] using hh)

def MatrixMatches (w : Chart) (X Y : Owner) := ∃ r : Equiv.Perm A,
  ∀ ij,cells w.1 w.2 ij=cells (fun g=>r.symm (X g)) (fun g=>r.symm (Y g)) ij
def PhysicalCover (C : Set Chart) := ∀ X Y : Owner, X≠Y →
  Function.Surjective X → Function.Surjective Y →
    ∃ w∈C, MatrixMatches w X Y ∨ MatrixMatches w Y X
def Paid (w : Chart) := ∀ v : Market, Positive v → Generic v →
  Fair v w.1 → Fair v w.2 → 3≤count v

private theorem use_paid {w : Chart} (p : Paid w) {X Y : Owner} (h : MatrixMatches w X Y)
    {v : Market} (hp : Positive v) (hg : Generic v) (f : Fair v X) (g : Fair v Y) : 3≤count v := by
  obtain ⟨r,h⟩ := h
  obtain ⟨s,px,py⟩ := match_cells _ _ _ _ r h
  rw [←count_names r s v]
  exact p _ (fun i a=>hp (r i) (s a)) (generic_names r s hg)
    (px ▸ fair_names r s f) (py ▸ fair_names r s g)

theorem nine_lower_of_paid_cover {C : Set Chart} (cover : PhysicalCover C)
    (paid : ∀ w∈C, Paid w) : ∀ v : Market, Nonnegative v → 3≤count v := by
  classical
  apply (threshold_iff (A:=A) (G:=G) 3).mpr
  intro v hp hg
  have two := AllInventory.nine_goods_two v (fun i g=>(hp i g).le)
  obtain ⟨X,hx,Y,hy,xy⟩ := Finset.one_lt_card.mp (show 1<(fairMaps v).card from two)
  have f : Fair v X := (mem_filter.mp hx).2
  have g : Fair v Y := (mem_filter.mp hy).2
  obtain ⟨w,hw,h|h⟩ := cover X Y xy (fair_surjective hp f) (fair_surjective hp g)
  · exact use_paid (paid w hw) h hp hg f g
  · exact use_paid (paid w hw) h hp hg g f

theorem positive_generic_nine_upper : 3 ∈ genericCounts A G := by
  obtain ⟨v,hp,hg,_,size⟩ := ValuationTools.TwoHouse.positive_witness_everywhere G (by decide)
  exact ⟨v,hp,hg,size⟩
theorem exact_nine_of_paid_cover {C : Set Chart} (cover : PhysicalCover C)
    (paid : ∀ w∈C, Paid w) : IsLeast (allCounts A G) 3 := by
  obtain ⟨v,hp,_,hc⟩ := positive_generic_nine_upper
  refine ⟨⟨v,fun i g=>(hp i g).le,hc⟩,?_⟩
  rintro t ⟨u,nn,rfl⟩;exact nine_lower_of_paid_cover cover paid u nn

end AllocationTheory.Incidence
