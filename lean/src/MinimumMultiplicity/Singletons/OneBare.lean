import MinimumMultiplicity.Singletons.Transposed
import MinimumMultiplicity.Singletons.Shifted
import MinimumMultiplicity.Singletons.Changing

namespace AllocationTheory.Singletons
open Finset ValuationTools.FiniteRepricing
open AllocationTheory.AllInventory (Agent val)
variable {n : Nat}
local notation "A" => Agent
local notation "G" => Fin (n+4)
local notation "Market" => (A→G→ℝ)
local notation "Owner" => (G→A)
namespace OneBare
def namesX (r : Equiv.Perm A) (X : Owner) : Owner := fun g=>r (X g)
def namesV (r : Equiv.Perm A) (v : Market) : Market := fun i=>v (r.symm i)
theorem names_packet (r : Equiv.Perm A) (X : Owner) (i:A) :
    packet (namesX r X) i = packet X (r.symm i) := by
  ext g
  rw [Shifted.memP,Shifted.memP]; change r (X g)=i ↔ X g=r.symm i
  exact ⟨fun h=>by rw [←h,Equiv.symm_apply_apply],fun h=>by rw [h,Equiv.apply_symm_apply]⟩
theorem names_fair (r : Equiv.Perm A) {v : Market} {X:Owner} (f:Fair v X) :
    Fair (namesV r v) (namesX r X) := by
  intro i j ij g gm
  rw [names_packet] at gm;rw [names_packet,names_packet]
  exact f _ _ (fun h=>ij (r.symm.injective h)) _ gm
def names_pair {v:Market} (p: Pair v) (r:Equiv.Perm A) : Pair (namesV r v) where
  X:=namesX r p.X
  Y:=namesX r p.Y
  ne:=fun eq=>p.ne (funext fun g=>r.injective (congrFun eq g))
  positive:=fun i=>p.positive (r.symm i)
  generic:=fun i=>p.generic (r.symm i)
  oldX:=names_fair r p.oldX
  oldY:=names_fair r p.oldY
  only:=by
    intro Z ok
    have old:=names_fair r.symm ok
    have vEq:namesV r.symm (namesV r v)=v:=by funext i; simp [namesV]
    rw [vEq] at old
    rcases p.only _ old with x|y
    · left;funext g;exact (r.apply_symm_apply (Z g)).symm.trans (congrArg r (congrFun x g))
    · right;funext g;exact (r.apply_symm_apply (Z g)).symm.trans (congrArg r (congrFun y g))

def WideLaw : Prop := ∀{t:Nat}{v:Agent→Fin (t+4)→ℝ}(p:@Pair t v){g h : Fin (t+4)},
    packet p.X 2={h} → g∈packet p.X 0 → p.Y=send p.X 2 g →
    2≤((packet p.X 0).erase g).card → 2≤(packet p.X 1).card → False

theorem wide_exit (law:WideLaw) {v:Market} (p:Pair v) {a b k:A} {h g:G}
    (ab:a≠b) (ak:a≠k) (bk:b≠k)
    (bare:packet p.X b={h}) (owned:p.X g=a) (next:p.Y=send p.X b g)
    (donorAfter:2≤((packet p.X a).erase g).card) (bank:2≤(packet p.X k).card) : False := by
  have gauge : ∀ a b k:A,a≠b→a≠k→b≠k→
     ∃ f:A→A,Function.Bijective f ∧ f a=0 ∧ f k=1 ∧ f b=2 := by decide
  obtain ⟨f,bij,fa,fk,fb⟩:=gauge _ _ _ ab ak bk
  let r:=Equiv.ofBijective f bij
  have r0:r.symm 0=a:=r.injective ((r.apply_symm_apply 0).trans fa.symm)
  have r1:r.symm 1=k:=r.injective ((r.apply_symm_apply 1).trans fk.symm)
  have r2:r.symm 2=b:=r.injective ((r.apply_symm_apply 2).trans fb.symm)
  let q:=names_pair p r
  have eq (i:A) : packet q.X i=packet p.X (r.symm i):=names_packet r p.X i
  have xm:g∈packet p.X a:=(Shifted.memP ..).mpr owned
  apply law q (g:=g) (h:=h)
  · simpa only [eq,r2] using bare
  · simpa only [eq,r0] using xm
  · change namesX r p.Y = send (namesX r p.X) 2 g
    rw [next];funext t;by_cases e:t=g
    · simp only [namesX,send,if_pos e]; exact fb
    · simp [namesX,send,e]
  · simpa only [eq,r0] using donorAfter
  · simpa only [eq,r1] using bank

theorem generic_exit (law:WideLaw) {v:Market} (p:Pair v) {b:A} {h:G}
    (bare:packet p.X b={h}): False := by
  by_cases gone:packet p.Y b={h}
  · exact fixed_bare_incompatible p bare gone
  obtain ⟨m⟩:=genuine_marks p bare gone
  by_cases perm:Same p
  · exact Transposed.same_exit p bare perm
  obtain ⟨a,g,ab,owned,next,_,_⟩:=donation_forced p perm bare
    (Changing.funded_if_bare_moves p m bare gone perm)
  have sz:width p.X b=1:=by simp [width,bare]
  have wide:=others_wide p p.oldX sz ab
  by_cases pair:width p.X a=2
  · exact Shifted.no_pair_donor p m ab.symm bare owned next pair
  obtain ⟨k,ka,kb⟩:=(by decide : ∀a b:A,∃k:A,k≠a ∧ k≠b) a b
  apply wide_exit law p ab ka.symm kb.symm bare owned next
  · have gm:g∈packet p.X a:=(Shifted.memP ..).mpr owned
    rw [card_erase_of_mem gm];change 2≤width p.X a-1; omega
  · exact others_wide p p.oldX sz kb

theorem weak_of_one (law:WideLaw) {m:Nat} (hm:3≤m) (v:A→Fin m→ℝ)
    (nn:Nonnegative v) {X:Fin m→A} (fx:Fair v X) (i:A) (bare:(packet X i).card=1) :
    3≤count v := by
  classical
  by_cases eq:m=3
  · subst m;exact three_at_three v nn
  obtain ⟨n,rfl⟩ : ∃n,m=n+4:=⟨m-4,by omega⟩
  by_contra! small
  obtain ⟨u,pos,gen,ord⟩:=pricing v nn
  have two:=AllInventory.at_least_two_all_rungs hm u (fun j g=>(pos j g).le)
  have eq:fairMaps u=fairMaps v:=eq_of_subset_of_card_le (inclusion v u ord)
    (show (fairMaps v).card≤(fairMaps u).card from (by omega : count v≤count u))
  have memEquiv (w:A→Fin (n+4)→ℝ) (Z:Fin (n+4)→A):Z∈fairMaps w↔Fair w Z:=by simp [fairMaps]
  have ux:Fair u X:=(memEquiv u X).mp (eq ▸ (memEquiv v X).mpr fx)
  obtain ⟨Y,y,ne⟩ : ∃Y:Fin (n+4)→A, Fair u Y ∧ X≠Y:=by
    by_contra! alone
    have sub :fairMaps u⊆{X}:=by
      intro Z hz; exact mem_singleton.mpr (alone Z ((memEquiv u Z).mp hz)).symm
    have one : count u≤1:=by simpa only [count,card_singleton] using card_le_card sub
    omega
  have su:count u<3:=by simpa only [count,eq] using small
  let p:Pair u:=⟨X,Y,ne,pos,gen,ux,y,only_of_small ne ux y su⟩
  obtain ⟨h,hx⟩:=card_eq_one.mp bare
  exact generic_exit law p (b:=i) hx
end OneBare
end AllocationTheory.Singletons
