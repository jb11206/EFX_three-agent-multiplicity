import MinimumMultiplicity.AllocationTheory.StrongPricing
import MinimumMultiplicity.AllocationTheory.ThreeMaps

namespace AllocationTheory.Assembly
open Finset ValuationTools.FiniteRepricing Incidence

structure Pair (v : Market) where
  X : Owner
  Y : Owner
  ne : X≠Y
  positive : Positive v
  generic : Generic v
  oldX : Fair v X
  oldY : Fair v Y
  only : ∀ Z : Owner,Fair v Z → Z=X ∨ Z=Y

theorem Pair.small {v : Market} (p : Pair v) : count v<3 := by
  classical
  have sub : fairMaps v⊆{p.X,p.Y} := by
    intro Z hz;simpa only [mem_insert,mem_singleton] using p.only Z (mem_filter.mp hz).2
  have cap := Finset.card_le_card sub
  have e : ({p.X,p.Y}:Finset Owner).card=2 := Finset.card_pair p.ne
  change (fairMaps v).card<3
  omega

theorem only_of_small {v : Market} {X Y : Owner} (ne : X≠Y) (x : Fair v X)
    (y : Fair v Y) (small : count v<3) : ∀ Z,Fair v Z → Z=X ∨ Z=Y := by
  intro Z z;by_contra! bad
  exact (not_le_of_gt small) (three_count_of_three ne bad.1.symm bad.2.symm x y z)

theorem exists_pair {v : Market} (hp : Positive v) (hg : Generic v) (h : count v<3) :
    Nonempty (Pair v) := by
  classical
  have two := AllInventory.nine_goods_two v (fun i g=>(hp i g).le)
  obtain ⟨X,hx,Y,hy,xy⟩:=Finset.one_lt_card.mp (show 1<(fairMaps v).card from two)
  have f : Fair v X := (mem_filter.mp hx).2
  have g : Fair v Y := (mem_filter.mp hy).2
  exact ⟨⟨X,Y,xy,hp,hg,f,g,only_of_small xy f g h⟩⟩

theorem exact_of_no_pair (B : Nat)
    (exit : ∀ v : Market,StrongPricing.Bounded B v → Pair v → False) : IsLeast (allCounts A G) 3 := by
  obtain ⟨v,hp,_,hc⟩:=Incidence.positive_generic_nine_upper
  refine ⟨⟨v,fun i g=>(hp i g).le,hc⟩,?_⟩
  rintro n ⟨w,nn,rfl⟩
  apply StrongPricing.bounded_threshold 3 B _ w nn
  intro u p g strong;by_contra! small
  exact exit u strong (exists_pair p g small).some

theorem packet_full (X : Owner) : AllInventory.Full (packet X) := by
  refine ⟨fun _=>subset_univ _,?_⟩
  intro g _;exact ⟨X g,mem_filter.mpr ⟨mem_univ _,rfl⟩,fun i h=>(mem_filter.mp h).2.symm⟩

theorem packet_efx {v : Market} {X : Owner} (nn : Nonnegative v) (ok : Fair v X) :
    AllInventory.EFX v (packet X) := by
  intro i j g hg
  by_cases ij:i=j
  · subst j;exact AllInventory.val_erase_le _ (nn i) g _ hg
  · exact ok i j ij g hg

theorem packet_inj : Function.Injective (fun X:Owner=>packet X) := by
  intro X Y eq;change packet X=packet Y at eq;funext g
  have m : g∈packet X (X g) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  rw [congrFun eq (X g)] at m
  exact (mem_filter.mp m).2.symm

theorem Pair.only_packets {v:Market} (p:Pair v) (Z:A→Finset G)
    (fz : AllInventory.Full Z) (ez : AllInventory.EFX v Z) :
    Z=packet p.X ∨ Z=packet p.Y := by
  let W := AllInventory.physicalOwner Z fz
  have pe : packet W=Z := funext (AllInventory.physical_packet Z fz)
  have h := p.only W (AllInventory.physical_fair v Z fz ez)
  exact h.imp (fun e=>pe.symm.trans (congrArg (fun w:Owner=>packet w) e))
    (fun e=>pe.symm.trans (congrArg (fun w:Owner=>packet w) e))

theorem Pair.surjX {v} (p:Pair v) : Function.Surjective p.X := fair_surjective p.positive p.oldX
theorem Pair.surjY {v} (p:Pair v) : Function.Surjective p.Y := fair_surjective p.positive p.oldY
def Pair.flip {v} (p : Pair v) : Pair v :=
  ⟨p.Y,p.X,p.ne.symm,p.positive,p.generic,p.oldY,p.oldX,fun z f=>(p.only z f).symm⟩

def Pair.rename {v} (p:Pair v) (r : Equiv.Perm A) (s : Equiv.Perm G) : Pair (rowPrice r s v) := by
  let X:=names r s p.X
  let Y:=names r s p.Y
  have ne : X≠Y := by
    intro eq; apply p.ne;funext g
    have := congrFun eq (s.symm g); simpa [X,Y,names] using congrArg r this
  have fx := fair_names r s p.oldX
  have fy := fair_names r s p.oldY
  exact ⟨X,Y,ne,fun i g=>p.positive _ _,generic_names r s p.generic,fx,fy,only_of_small ne fx fy (by simpa only [count_names] using p.small)⟩

theorem bounded_names {B : Nat} {v:Market} (bd : StrongPricing.Bounded B v)
    (r : Equiv.Perm A) (s : Equiv.Perm G) : StrongPricing.Bounded B (rowPrice r s v) := by
  let e : (A×G)≃(A×G):=r.prodCongr s
  intro c lim nonzero
  let d : A×G→ℤ:=fun p=>c (e.symm p)
  have nz : d≠0 := by
    intro eq;apply nonzero;funext g
    have := congrFun eq (e g);simpa [d] using this
  have pay := bd d (fun p=>lim _) nz
  have same : StrongPricing.evalForm c (rowPrice r s v)=StrongPricing.evalForm d v := by
    unfold StrongPricing.evalForm StrongPricing.eval
    apply Fintype.sum_equiv e _ _
    intro a;change (c a:ℝ)*v (r a.1) (s a.2)=(c (e.symm (e a)):ℝ)*v (r a.1) (s a.2)
    rw [e.symm_apply_apply]
  rw [same];exact pay

end AllocationTheory.Assembly
