import MinimumMultiplicity.AllocationTheory.Unmatched.CrossRow
import MinimumMultiplicity.AllocationTheory.StableSeat
namespace AllocationTheory.AllInventory.Unmatched
open Finset ValuationTools.FiniteRepricing
variable {k:Nat}
local notation "G" => Fin (k+3)
local notation "Pay" => Agent→G→ℝ
local notation "Board" => Agent→Finset G

private theorem minimal_cross {w:G→ℝ}(nn:∀x,0≤w x)(K:Finset G){p:G}(notK:p∉K)
    {h:ℝ}(small:val w K<h)(large:h<val w (insert p K)):
    ∃ T⊆K, h<val w (insert p T) ∧ ∀ x∈insert p T,val w ((insert p T).erase x)≤h := by
  classical
  let L:=K.powerset.filter fun T=>h<val w (insert p T)
  have mem (T:Finset G):T∈L ↔ T⊆K ∧ h<val w (insert p T):=by simp [L]
  have nk:L.Nonempty:=⟨K,(mem K).mpr ⟨Subset.rfl,large⟩⟩
  obtain ⟨T,mt,minimum⟩:=Finset.exists_min_image L Finset.card nk
  obtain ⟨tk,ht⟩:=(mem T).mp mt
  refine ⟨T,tk,ht,?_⟩
  intro x mx
  rcases mem_insert.mp mx with rfl|xt
  · have nt:x∉T:=fun y=>notK (tk y)
    simpa [nt] using (val_mono w nn tk).trans small.le
  · have ne:p≠x:=fun e=>notK (e ▸ tk xt)
    rw [erase_insert_of_ne ne]
    by_contra! h
    have low:=minimum (T.erase x) ((mem _).mpr ⟨(erase_subset ..).trans tk,h⟩)
    exact (not_le_of_gt (card_erase_lt_of_mem xt)) low

private theorem original_cut {v:Pay}{X:Board}(s:Stock v X)(F:Finset G)(f:F⊆X 0∪X 1):
    FloorTrim.Cut univ ((X 0∪X 1)\F) F (X 2):=by
  have off:=disjoint_union_left.mpr ⟨full_disjoint X s.adm.1 (by decide:(0:Agent)≠2),full_disjoint X s.adm.1 (by decide:(1:Agent)≠2)⟩
  refine ⟨disjoint_left.mpr (fun x hx m=>(mem_sdiff.mp hx).2 m),off.mono_left sdiff_subset,off.mono_left f,?_⟩
  ext x
  simp only [mem_union,mem_sdiff,mem_univ,iff_true]
  by_cases a:x∈F
  · exact Or.inl (Or.inr a)
  rcases full_cover X s.adm.1 x with m|m|m
  · exact Or.inl (Or.inl ⟨Or.inl m,a⟩)
  · exact Or.inl (Or.inl ⟨Or.inr m,a⟩)
  · exact Or.inr m

private theorem as_full {A B C:Finset G}(c:FloorTrim.Cut univ A B C):
    Full (![A,B,C]:Board):=by
  apply full_three _ _ _ c.fd c.fe c.de
  intro x;have q:x∈A∪B∪C:=by rw[c.full];exact mem_univ x
  simpa only [mem_union,or_assoc] using q

theorem Stock.minimal_top_exit {v:Pay}{X:Board}(s:Stock v X)(pos:Positive v)
    (gen:∀i,DistinctRow (v i))(few:¬3≤count v)
    {g1 g2:G}(d1:TerminalData v X 1 g1)(d2:TerminalData v X 2 g2)
    {p:G}(mp:p∈X 0)
    (mixed:val (v 2) ((X 2).erase g2) ≤ v 2 g2+val (v 2) ((X 0).erase p))
    (low:∀ z∈insert p (X 1),val (v 2) ((insert p (X 1)).erase z)≤val (v 2) ((X 2).erase g2))
    (cap:∀ (F:Finset G), F⊆X 0∪X 1 → F≠X 1 →
      (∀z∈F,val (v 1) (F.erase z)≤val (v 1) ((X 2).erase g1)) →
      (∀z∈F,val (v 2) (F.erase z)≤val (v 2) ((X 2).erase g2)) →
      val (v 2) ((X 2).erase g2)≤v 2 g2+val (v 2) ((X 0∪X 1)\F) →
      val (v 0) F≤val (v 0) (X 0)) : False :=by
  let K:=X 1
  let L:=X 0
  let R:=X 2
  let W:=X 0∪X 1
  let h:=val (v 1) (R.erase g1)
  have lk:=full_disjoint X s.adm.1 (by decide:(0:Agent)≠1)
  have pk:p∉K:=fun e=>disjoint_left.mp lk mp e
  have no:(∀T:Finset G, insert p T≠K):=fun T e=>pk (e ▸ mem_insert_self p T)
  have sub (T:Finset G)(a:T⊆K):insert p T⊆W:=
    insert_subset (mem_union_left _ mp) (a.trans subset_union_right)
  have resid (T:Finset G)(a:T⊆K):L.erase p ⊆ W\(insert p T):=by
    intro x m;obtain ⟨xp,xl⟩:=mem_erase.mp m
    exact mem_sdiff.mpr ⟨mem_union_left _ xl,fun hi=>(mem_insert.mp hi).elim xp (fun u=>disjoint_left.mp lk xl (a u))⟩
  have charge (T:Finset G)(a:T⊆K)
      (j:∀x∈insert p T,val (v 1) ((insert p T).erase x)≤h):val (v 0) (insert p T)≤val (v 0) L:=by
    apply cap _ (sub T a) (no T) j
    · intro z mz
      have t:=insert_subset_insert p a
      exact (val_mono _ (fun x=>(pos 2 x).le) (erase_subset_erase z t)).trans (low z (t mz))
    · exact mixed.trans (add_le_add_right (val_mono _ (fun x=>(pos 2 x).le) (resid T a)) _)
  have jump:h<val (v 1) (insert p K):=by
    by_contra! b
    have slip:=charge K Subset.rfl (fun x m=>(val_erase_le _ (fun t=>(pos 1 t).le) _ _ m).trans b)
    rw [val_insert _ _ _ pk] at slip
    linarith [s.ordered,pos 0 p]
  obtain ⟨T,tk,jhigh,jhead⟩:=minimal_cross (fun x=>(pos 1 x).le) K pk d1.overQ jump
  let F:=insert p T
  let D:=W\F
  have fsub:=sub T tk
  have fh:val (v 0) F≤val (v 0) L:=charge T tk jhead
  have sum (i:Agent):val (v i) D+val (v i) F=val (v i) L+val (v i) K:=by
    have e:val (v i) D+val (v i) F=val (v i) W:=sum_sdiff fsub
    exact e.trans (val_union _ _ _ lk)
  have high:val (v 0) (X 0)<val (v 0) D:=by linarith [sum 0,s.ordered]
  have jD:val (v 1) D<val (v 1) F:=by linarith [sum 1,d1.overP,d1.overQ]
  have fullCut:=original_cut s F fsub
  have jR:∀x∈R,val (v 1) (R.erase x)≤val (v 1) F:=by
    intro x m
    have a:=d1.least x m
    have e:=val_erase (v 1) x R m
    have e':=val_erase (v 1) g1 R d1.mem
    linarith
  have jFair:Accepts v 1 ![D,F,R] 1:=by
    intro j z m;fin_cases j
    · exact (val_erase_le _ (fun x=>(pos 1 x).le) z D m).trans jD.le
    · exact val_erase_le _ (fun x=>(pos 1 x).le) _ _ m
    · exact jR z m
  have full2:Full (![D,R,F]:Board):=as_full ⟨fullCut.fe,fullCut.fd,fullCut.de.symm,by rw[union_right_comm,fullCut.full]⟩
  obtain ⟨b,max,bR⟩:=s.external_budget pos gen few (i:=2) (by decide)
  let v':=rowPrice (Equiv.swap (0:Agent) 2) v
  have pos':Positive v':=fun i=>pos ((Equiv.swap (0:Agent) 2) i)
  have trial:Accepts v' 1 ![D,R,F] 2:=by
    intro j z m;fin_cases j
    · exact jFair 0 z m
    · exact jFair 2 z m
    · exact jFair 1 z m
  have bound:=strict_potential_cap v' pos' max D R F full2 1 (Or.inl rfl) trial
  change val (v 2) D≤b ∨ val (v 2) R≤b at bound
  have iD:val (v 2) D≤val (v 2) R:=(bound.resolve_right (not_le_of_gt bR)).trans bR.le
  have iFair:Accepts v 2 ![D,F,R] 2:=by
    intro j z m;fin_cases j
    · exact (val_erase_le _ (fun x=>(pos 2 x).le) _ _ m).trans iD
    · have a:insert p T⊆insert p K:=insert_subset_insert p tk
      exact ((val_mono _ (fun x=>(pos 2 x).le) (erase_subset_erase z a)).trans (low z (a m))).trans (val_erase_le _ (fun x=>(pos 2 x).le) _ _ d2.mem)
    · exact val_erase_le _ (fun x=>(pos 2 x).le) _ _ m
  have fair:=strict_stable_seat v pos s.floor D F R fullCut high jFair iFair
  have old:D=K:=s.all_middle pos few (as_full fullCut) fair
  have tne:T.Nonempty:=by
    by_contra! e
    have lp: v 1 p≤val (v 1) L:=by
      have a:=val_mono (v 1) (fun x=>(pos 1 x).le) (singleton_subset_iff.mpr mp)
      simpa [val] using a
    have eh : val (v 1) ((X 2).erase g1) < v 1 p := by simpa only [e,insert_empty_eq,val,Finset.sum_singleton] using jhigh
    exact (not_lt_of_ge ((lp.trans d1.overP.le))) eh
  obtain ⟨t,mt⟩:=tne
  exact (mem_sdiff.mp (show t∈D by rw[old];exact tk mt)).2 (mem_insert_of_mem mt)

end AllocationTheory.AllInventory.Unmatched
