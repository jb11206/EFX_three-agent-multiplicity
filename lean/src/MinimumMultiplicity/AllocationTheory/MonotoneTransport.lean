import MinimumMultiplicity.AllocationTheory.RowExits
import MinimumMultiplicity.AllocationTheory.ThreeMaps
namespace EFXJoint
open Finset ValuationTools.FiniteRepricing
variable {I G : Type} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
omit [Fintype I] in

theorem between_pure (X Y Z : G→I) (a b : I) (ab : a≠b)
    (pure : ∀ g,X g≠Y g → X g=a ∧ Y g=b)
    (between : ∀ g,Z g=X g ∨ Z g=Y g)
    (v : I→G→ℝ) (nn : Nonnegative v) (x : Fair v X) (y : Fair v Y) : Fair v Z := by
  have move {P Q : G→I} {u : I} (d : ∀ g,P g≠Q g → P g=u)
      (z : ∀ g,Z g=P g ∨ Z g=Q g) {i : I} (ne : i≠u) :
      packet P i⊆packet Z i := by
    intro g hg
    have e := (mem_filter.mp hg).2
    have eq : P g=Q g := by by_contra no;exact ne (e.symm.trans (d g no))
    exact mem_filter.mpr ⟨mem_univ _,(z g).elim (fun k=>k.trans e) (fun k=>k.trans (eq.symm.trans e))⟩
  have back {P Q : G→I} {u : I} (d : ∀ g,P g≠Q g → Q g=u)
      (z : ∀ g,Z g=P g ∨ Z g=Q g) {j : I} (ne : j≠u) :
      packet Z j⊆packet P j := by
    intro g hg;have e := (mem_filter.mp hg).2
    rcases z g with h|h
    · exact mem_filter.mpr ⟨mem_univ _,h.symm.trans e⟩
    · have eq : P g=Q g := by by_contra no;exact ne (e.symm.trans (h.trans (d g no)))
      exact mem_filter.mpr ⟨mem_univ _,eq.trans (h.symm.trans e)⟩
  have rev (g:G) := (between g).symm
  have useP {P : G→I} {i j : I} (ij:i≠j) {g:G} (gg:g∈packet Z j)
      (own : packet P i⊆packet Z i) (fr : packet Z j⊆packet P j) (ok : Fair v P) :
      payment v i ((packet Z j).erase g)≤payment v i (packet Z i) := by
    have mono {S T:Finset G} (st:S⊆T) : payment v i S≤payment v i T :=
      Finset.sum_le_sum_of_subset_of_nonneg st (fun h _ _=>nn i h)
    exact (mono (Finset.erase_subset_erase g fr)).trans ((ok i j ij g (fr gg)).trans (mono own))
  intro i j ij g gg
  by_cases k : i≠a ∧ j≠b
  · exact useP ij gg (move (fun g h=>(pure g h).1) between k.1)
      (back (fun g h=>(pure g h).2) between k.2) x
  · have l : i≠b ∧ j≠a := by grind
    exact useP ij gg (move (fun g h=>(pure g h.symm).2) rev l.1)
      (back (fun g h=>(pure g h.symm).1) rev l.2) y

end EFXJoint
namespace AllocationTheory.Incidence
open ValuationTools.FiniteRepricing
structure PureReceipt where
  old₁ : Nat
  old₂ : Nat
  mid : Nat
  a : A
  b : A
  key : List Nat

def PureReceipt.w (c : PureReceipt) : Chart := (baseOwner c.old₁,baseOwner c.old₂)
def PureReceipt.z (c : PureReceipt) : Owner := baseOwner c.mid
def PureReceipt.checks (c : PureReceipt) : Prop :=
  c.w.1≠c.w.2 ∧ c.w.1≠c.z ∧ c.w.2≠c.z ∧ c.a≠c.b ∧
  (∀ g,c.w.1 g≠c.w.2 g → c.w.1 g=c.a ∧ c.w.2 g=c.b) ∧
  (∀ g,c.z g=c.w.1 g ∨ c.z g=c.w.2 g) ∧ vec (cells c.w.1 c.w.2)=c.key
instance (c : PureReceipt) : Decidable c.checks := by unfold PureReceipt.checks;infer_instance
theorem PureReceipt.valid (c : PureReceipt) (h : c.checks) : CodePaid c.key := by
  obtain ⟨ne,d,e,ab,moves,z,id⟩:=h
  refine ⟨c.w,id,?_⟩
  intro v hp _ x y
  have mid := EFXJoint.between_pure _ _ _ c.a c.b ab moves z v (fun i g=>(hp i g).le) x y
  exact three_count_of_three ne d e x y mid

def pureThree : List PureReceipt := [
  ⟨19638,19314,19557,2,1,[2,0,0,0,2,0,0,2,3]⟩,
  ⟨19638,18585,19557,2,1,[2,0,0,0,2,0,0,3,2]⟩,
  ⟨19557,17613,19071,2,0,[2,0,0,0,3,0,2,0,2]⟩]
private theorem pure_checks : pureThree.all (fun c=>decide c.checks)=true := by decide
def pureKeys := pureThree.map PureReceipt.key
theorem paid_pureCodes (l : List Nat) (h : l∈pureKeys) : CodePaid l := by
  obtain ⟨c,hc,rfl⟩:=List.mem_map.mp h
  exact c.valid (of_decide_eq_true (List.all_eq_true.mp pure_checks c hc))
def adaptiveCodes := liveCodes.filter (fun l=>!pureKeys.contains l)

theorem exact_nine_of_adaptive
    (single : ∀ X Y : Owner, X≠Y → (∃ i,(packet X i).card=1) → Paid (X,Y))
    (repo : ∀ l∈adaptiveCodes, CodePaid l) : IsLeast (allCounts A G) 3 := by
  apply exact_nine_of_remaining single
  intro l hl; by_cases h : l∈pureKeys
  · exact paid_pureCodes l h
  · exact repo l (List.mem_filter.mpr ⟨hl,by simpa using h⟩)
end AllocationTheory.Incidence
