import MinimumMultiplicity.Stationary.RawReserve
import MinimumMultiplicity.AllocationTheory.CrossingBankExact

namespace AllocationTheory.AllInventory.Unmatched
open Finset ValuationTools.FiniteRepricing
variable {k:Nat}
local notation "G" => Fin (k+3)
local notation "Price" => Agent → G → ℝ
local notation "Bills" => Agent → Finset G

def LowHead (v:Price) (X:Bills) (i:Agent) (g:G):Prop:=
  ∀z∈insert g (X 1),val (v i) ((insert g (X 1)).erase z)≤val (v i) ((X 2).erase g)

private theorem extract_high {v:Price} {X:Bills} (s:Stock v X) (pos:Positive v)
    {i:Agent} {g:G} (d:TerminalData v X i g) (nol:¬LowHead v X i g):
    ∃y∈X 1, val (v i) ((X 2).erase g)<val (v i) (insert g ((X 1).erase y)) ∧ ((X 1).erase y).Nonempty :=by
  unfold LowHead at nol;push Not at nol
  obtain ⟨y,ym,high⟩:=nol
  have gk:g∉X 1:=fun m=> (by decide:(2:Agent)≠1) (full_owner_unique X s.adm.1 d.mem m)
  rcases mem_insert.mp ym with rfl|yk
  · rw[erase_insert gk] at high;exact False.elim ((not_lt_of_ge d.overQ.le) high)
  have neq:g≠y:=fun e=>gk (e ▸ yk)
  rw[erase_insert_of_ne neq] at high
  refine ⟨y,yk,high,?_⟩
  by_contra! e
  rw[e,insert_empty_eq] at high
  have h:v i g≤val (v i) ((X 2).erase g):=by
    obtain ⟨t,tm⟩:((X 2).erase g).Nonempty:=by
      by_contra! no;have h:0<val (v i) ((X 2).erase g):=(val_nonneg _ (fun x=>(pos i x).le) _).trans_lt d.overP
      rw[no,val_empty] at h;exact (lt_irrefl _ h)
    have ge:=val_mono (v i) (fun x=>(pos i x).le) (singleton_subset_iff.mpr tm)
    exact (d.least t (mem_of_mem_erase tm)).trans (by simpa [val] using ge)
  exact (not_lt_of_ge h) (by simpa [val] using high)

private theorem grow_cross {K R:Finset G} (kr:Disjoint K R) {y g:G} (yk:y∈K) (gr:g∈R)
    (nk:(K.erase y).Nonempty) (nr:(R.erase g).Nonempty):
    CrossingScalar.Cross K R (insert g (K.erase y)) (insert y (R.erase g)):=by
  have yr:y∉R:=disjoint_left.mp kr yk
  have gk:g∉K:=fun m=>disjoint_left.mp kr m gr
  have gy:g≠y:=fun e=>yr (e ▸ gr)
  refine ⟨disjoint_left.mpr ?_,?_,?_,?_,?_,?_⟩
  · intro x l r
    rcases mem_insert.mp l with rfl|u
    · rcases mem_insert.mp r with eq|w
      · exact gy eq
      · exact (mem_erase.mp w).1 rfl
    · rcases mem_insert.mp r with rfl|w
      · exact (mem_erase.mp u).1 rfl
      · exact disjoint_left.mp kr (mem_of_mem_erase u) (mem_of_mem_erase w)
  · ext x;simp only [mem_union,mem_insert,mem_erase];by_cases xg:x=g <;>by_cases xy:x=y <;>simp_all <;>tauto
  · obtain ⟨x,h⟩:=nk;exact ⟨x,mem_inter.mpr ⟨mem_insert_of_mem h,mem_of_mem_erase h⟩⟩
  · exact ⟨g,mem_inter.mpr ⟨mem_insert_self ..,gr⟩⟩
  · exact ⟨y,mem_inter.mpr ⟨mem_insert_self ..,yk⟩⟩
  · obtain ⟨x,h⟩:=nr;exact ⟨x,mem_inter.mpr ⟨mem_insert_of_mem h,mem_of_mem_erase h⟩⟩

private theorem only_old {v:Price} {X:Bills} (s:Stock v X) (pos:Positive v) (few:¬3≤count v):
    OnlyReceipts v (fun T=>val (v 0) (X 0)<val (v 0) T→T=X 1):=by
  intro Z f e i h
  have z:=s.all_middle pos few f e
  have high:val (v 0) (X 0)<val (v 0) (Z 0):=z.symm ▸ s.ordered
  fin_cases i
  · exact z
  · have c:=cap3 pos s.floor f (show (2:Agent)≠0 by decide) (show (0:Agent)≠1 by decide) (by decide) (by decide) (e 2)
    exact False.elim ((not_le_of_gt h) (c.resolve_left (not_le_of_gt high)))
  · have c:=cap3 pos s.floor f (show (1:Agent)≠0 by decide) (show (0:Agent)≠2 by decide) (by decide) (by decide) (e 1)
    exact False.elim ((not_le_of_gt h) (c.resolve_left (not_le_of_gt high)))

theorem Stock.one_low {v:Price} {X:Bills} (s:Stock v X) (pos:Positive v) (few:¬3≤count v)
    {g z:G} (a:TerminalData v X 1 g) (b:TerminalData v X 2 z):LowHead v X 1 g ∨ LowHead v X 2 z:=by
  by_contra! bad
  obtain ⟨y,yk,hD,nk⟩:=extract_high s pos a bad.1
  obtain ⟨w,wk,hB,_⟩:=extract_high s pos b bad.2
  let K:=X 1;let R:=X 2;let L:=X 0
  let D:=insert g (K.erase y);let E:=insert y (R.erase g)
  let h:=val (v 1) (R.erase g)
  have kr:Disjoint K R:=full_disjoint X s.adm.1 (by decide:(1:Agent)≠2)
  have yr:y∉R:=disjoint_left.mp kr yk
  have zk:z∉K:=fun m=>disjoint_left.mp kr m b.mem
  have nr:(R.erase g).Nonempty:=by
    by_contra! n;have h0:0<val (v 1) (R.erase g):=(val_nonneg _ (fun x=>(pos 1 x).le) _).trans_lt a.overP
    rw[n,val_empty] at h0;exact (lt_irrefl _ h0)
  have cx:CrossingScalar.Cross K R D E:=grow_cross kr yk a.mem nk nr
  have hE:h<val (v 1) E:=by simp only [E,val_insert _ _ _ (fun m=>yr (mem_of_mem_erase m)),h];linarith [pos 1 y]
  have tail (x:G)(m:x∈R):val (v 1) (R.erase x)≤h:=by
    dsimp[h];linarith [a.least x m,val_erase (v 1) x R m,val_erase (v 1) g R a.mem]
  have second:val (v 2) L+val (v 2) L≤val (v 2) (K∪R):=by
    change val (v 2) ((X 2).erase z)<val (v 2) (insert z (K.erase w)) at hB
    rw[val_insert _ _ _ (fun m=>zk (mem_of_mem_erase m))] at hB
    rw[val_union _ _ _ kr];have rem:=val_erase (v 2) z R b.mem
    have ge:=val_erase_le (v 2) (fun x=>(pos 2 x).le) w K wk
    have low:val (v 2) L<val (v 2) (R.erase z):=b.overP
    linarith
  obtain ⟨U,V,cr,u0,v0,vf,pu,pv⟩:=CrossingScalar.divideChoose (v 1) (v 2) (pos 1) (fun t=>(pos 2 t).le)
    K R D E cx h (val (v 2) L) hD hE
    (fun x m=>(val_erase_le (v 1) (fun t=>(pos 1 t).le) x K m).trans a.overQ.le) tail second
  have par:FloorTrim.Cut univ L U V:=by
    have sep:Disjoint L (U∪V):=by rw[cr.full];exact disjoint_union_right.mpr ⟨full_disjoint X s.adm.1 (by decide:(0:Agent)≠1),full_disjoint X s.adm.1 (by decide:(0:Agent)≠2)⟩
    refine ⟨sep.mono_right subset_union_left,sep.mono_right subset_union_right,cr.separate,?_⟩
    rw[union_assoc,cr.full,←union_assoc];ext x;simpa only [mem_union,mem_univ,iff_true,or_assoc] using full_cover X s.adm.1 x
  have nn(i:Agent)(t:G):0≤v i t:=(pos i t).le
  have a1:Accepts v 1 ![L,U,V] 1 := by
    intro j x m;fin_cases j
    · exact (val_erase_le _ (nn 1) x L m).trans (a.overP.le.trans u0.le)
    · exact val_erase_le _ (nn 1) x U m
    · exact pu x m
  have a2:Accepts v 2 ![L,U,V] 2 := by
    intro j x m;fin_cases j
    · exact (val_erase_le _ (nn 2) x L m).trans vf
    · exact pv x m
    · exact val_erase_le _ (nn 2) x V m
  have full:Full (![L,U,V]:Bills):=by
    apply full_three L U V par.fd par.fe par.de;intro x;have m:x∈L∪U∪V:=by rw[par.full];exact mem_univ x
    simpa only [mem_union,or_assoc] using m
  have fair:EFX v (![L,U,V]:Bills):=by
    apply crossing_bank_lifts_at_floor v pos s.floor L U V full le_rfl a1 a2 _ (only_old s pos few)
    · intro T known hi incl;have eq:=known hi;subst T;obtain ⟨x,m⟩:=cr.ex;exact disjoint_left.mp cr.separate (incl (mem_inter.mp m).2) (mem_inter.mp m).1
    · intro T known hi incl;have eq:=known hi;subst T;obtain ⟨x,m⟩:=cr.dx;exact disjoint_left.mp cr.separate (mem_inter.mp m).1 (incl (mem_inter.mp m).2)
  have eq:L=K:=s.all_middle pos few (Y:=(![L,U,V]:Bills)) full fair
  exact (ne_of_lt s.ordered) (congrArg (val (v 0)) eq)

end AllocationTheory.AllInventory.Unmatched
