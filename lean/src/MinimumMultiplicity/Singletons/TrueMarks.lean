import MinimumMultiplicity.Singletons.PriceCuts
namespace AllocationTheory.Singletons
open Finset ValuationTools.FiniteRepricing
open AllocationTheory.AllInventory (Agent val reorder Accepts)
variable {n:Nat}
local notation "A" => Agent
local notation "G" => Fin (n+4)
local notation "Market" => (A→G→ℝ)
local notation "Owner" => (G→A)
local notation "Board" => (A→Finset G)
def Pair.board {v:Market} (p: Pair v) (side:Bool) : Board := if side then packet p.Y else packet p.X

structure Marks {v : Market} (p : Pair v) where
  floor : A→ℝ
  side : A→Bool
  other : A→A
  away : ∀ i,other i≠i
  actual : ∀ i,BareSpecial.MaximalPotential (AllInventory.rowPrice (Equiv.swap 0 i) v) (floor i)
  grant : ∀ i,AllInventory.Accepts v i (p.board (side i)) (other i)
  own : ∀ i,floor i≤AllInventory.val (v i) (p.board (side i) i)
  alt : ∀ i,floor i≤AllInventory.val (v i) (p.board (side i) (other i))

theorem genuine_marks {v:Market} (p:Pair v) {a:A} {h:G} (hx:packet p.X a={h})
    (gone:packet p.Y a≠{h}):Nonempty (Marks p):=by
  classical
  have move:packet p.X a≠packet p.Y a:=fun e=>gone (e.symm.trans hx)
  have get:=p.exhaustive.mark_all_from_moving_bare p.positive p.generic hx move
  have one (i:A) : ∃(b:ℝ)(s:Bool)(j:A), j≠i ∧
    BareSpecial.MaximalPotential (AllInventory.rowPrice (Equiv.swap 0 i) v) b ∧
    Accepts v i (p.board s) j ∧ b≤val (v i) (p.board s i) ∧ b≤val (v i) (p.board s j):=by
    obtain ⟨b,max,⟨j,ji,acc,eq⟩|⟨j,ji,acc,eq⟩⟩:=get i
    · exact ⟨b,false,j,ji,max,acc,eq ▸ min_le_left ..,eq ▸ min_le_right ..⟩
    · exact ⟨b,true,j,ji,max,acc,eq ▸ min_le_left ..,eq ▸ min_le_right ..⟩
  choose b s j ji mx ac ow al using one
  exact ⟨⟨b,s,j,ji,mx,ac,ow,al⟩⟩

namespace Shifted
theorem trio : ∀ a b c:A,a≠b→a≠c→b≠c→∀j,j=a ∨ j=b ∨ j=c:=by decide
theorem memP (X:Owner) (g:G) (i:A):g∈packet X i ↔ X g=i:=by simp [packet]
end Shifted

theorem packet_separates (X : Owner) (sur : Function.Surjective X) : Function.Injective (packet X) := by
  intro i j eq;obtain ⟨g,gg⟩:=sur i
  exact gg.symm.trans ((Shifted.memP _ _ _).mp (eq ▸ (Shifted.memP _ _ _).mpr gg))
theorem rigid_next {v:Market} (p:Pair v) (m:Marks p) (i:A) (rig:Rigid v (packet p.X) i):m.side i=true:=by
  cases hs:m.side i
  · have ac:=m.grant i;rw [hs] at ac;exact (rig _ (m.away _) ac).elim
  · rfl
theorem bare_values_deficient_below_house {v:Market} (p:Pair v) (diff:¬Same p) {a b:A} (ab:a≠b)
    {h:G} (hx:packet p.X a={h}) (debt:val (v b) (packet p.X b)<v b h):
    val (v a) (packet p.X b)<v a h:=by
  by_contra! no
  have aa:=packet_efx (fun i g=>(p.positive i g).le) p.oldX
  have rich:Accepts v a (packet p.X) b:=by
    intro j g gm;apply (aa a j g gm).trans;simpa [hx,AllInventory.val] using no
  have ba:=deficit_alternate p hx debt
  let e:=Equiv.swap a b
  have ac (i:A):Accepts v i (packet p.X) (e i):=by
    by_cases ia:i=a
    · subst i;simpa [e] using rich
    by_cases ib:i=b
    · subst i;simpa [e] using ba
    · simp [e,Equiv.swap_apply_of_ne_of_ne ia ib];exact aa i
  rcases p.only_packets _ (AllInventory.full_reorder _ (packet_full p.X) e)
    (AllInventory.fair_reordered v _ e ac) with ex|ey
  · apply ab;apply packet_separates _ p.surjX
    simpa [e,reorder] using (congrFun ex a).symm
  · exact no_same_reorder diff e ey
private theorem two_off_labels (g:G) : ∃ x y:G, x≠g ∧ y≠g ∧ x≠y := by
  let a:G:=⟨0,by omega⟩
  let b:G:=⟨1,by omega⟩
  let c:G:=⟨2,by omega⟩
  have ab:a≠b:=fun e=>(by decide : (0:Nat)≠1) (congrArg Fin.val e)
  have ac:a≠c:=fun e=>(by decide : (0:Nat)≠2) (congrArg Fin.val e)
  have bc:b≠c:=fun e=>(by decide : (1:Nat)≠2) (congrArg Fin.val e)
  by_cases ga:a=g
  · exact ⟨b,c,fun e=>ab (ga.trans e.symm),fun e=>ac (ga.trans e.symm),bc⟩
  by_cases gb:b=g
  · exact ⟨a,c,ga,fun e=>bc (gb.trans e.symm),ac⟩
  exact ⟨a,b,ga,gb,ab⟩

private theorem off_labels (g:G) : ∃ x y:G,x≠g ∧ y≠g ∧ y≠x:=by
  obtain ⟨x,y,xg,yg,xy⟩:=two_off_labels g;exact ⟨x,y,xg,yg,xy.symm⟩
theorem atom_le_floor {v : Market} (p : Pair v) (m : Marks p) (i : A) (g : G)
    (fresh : packet p.X i ≠ {g} ∨ packet p.Y i ≠ {g}) : v i g ≤ m.floor i := by
  let e := Equiv.swap (0:A) i
  have ei : e 0=i := Equiv.swap_apply_left ..
  let u := AllInventory.rowPrice e v
  have up : AllInventory.Positive u := fun a k => p.positive (e a) k
  let P := reorder (packet p.X) e
  let Q := reorder (packet p.Y) e
  have only : BareSpecial.Catalogue u P Q := BareSpecial.catalogue_names v _ _ p.only_packets e
  obtain ⟨x,y,xg,yg,yx⟩ := (off_labels g)
  let S : Finset G := univ\{g}
  have xs : x∈S := by simp [S,xg]
  have ys : y∈S\{x} := by simp [S,yg,yx]
  have cut (a:A) : BareSpecial.Cuts.Raw (u a) S {g} {x} := by
    refine ⟨singleton_subset_iff.mpr xs,singleton_nonempty _,⟨y,ys⟩,?_,?_⟩
    all_goals intro t ht; obtain rfl:=mem_singleton.mp ht
    · simpa [AllocationTheory.CrossingScalar.cash] using (up a x).le
    · simpa [AllocationTheory.CrossingScalar.cash,AllInventory.val] using
        (AllInventory.val_nonneg (u a) (fun z=>(up a z).le) (S\{x}))
  have old : P 0 ≠ {g} ∨ Q 0 ≠ {g} := by simpa [P,Q,reorder,ei] using fresh
  have out := BareSpecial.Cuts.scalar_s u up (m.actual i) P Q only {g} {x} {x} old (cut 1) (cut 2)
  simpa [AllInventory.val,u,AllInventory.rowPrice,ei] using out

end AllocationTheory.Singletons
