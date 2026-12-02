import MinimumMultiplicity.ExteriorGeometry.TwoFloors
import MinimumMultiplicity.AllocationTheory.UniqueDoubleBoard

namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

theorem two_completions_high (v : Price) (hp : Positive v) {b : ℝ} (m : MaximalPotential v b)
    (K:Finset G) (high:b<val (v 0) K) (f h:ℝ)
    (fa:∀g∈K,val (v 1) (K.erase g)≤f) (fb:∀g∈K,val (v 2) (K.erase g)≤h)
    (a:TwoRow.RawFloor (v 1) (bankPool K) f) (c:TwoRow.RawFloor (v 2) (bankPool K) h) :
    ∃X Y:Bills,Full X ∧ EFX v X ∧ Full Y ∧ EFX v Y ∧ X 0=K ∧ Y 0=K ∧ X≠Y := by
  let S:=bankPool K
  obtain ⟨U,W,dif,u,w⟩:=TwoRow.two_cuts_two_floors (v 1) (v 2) (fun g=>(hp 1 g).le) (fun g=>(hp 2 g).le) _ f h a c
  let board (T:Finset G):Bills:=![K,T,S\T]
  have ok (T:Finset G) (q:TwoRow.PaidFloors (v 1) (v 2) f h S T) : Full (board T) ∧ EFX v (board T) := by
    have d:Disjoint T (S\T):=disjoint_left.mpr fun x ht hd=>(mem_sdiff.mp hd).2 ht
    have join : T∪(S\T)=S:=union_sdiff_of_subset q.sub
    have full:=full_from_bank_pool d join
    refine ⟨full,strict_crossing_bank_lifts v hp m _ _ _ full high ?_ ?_⟩
    · intro j g mg;fin_cases j
      · exact (fa g mg).trans q.first
      · exact val_erase_le _ (fun x=>(hp 1 x).le) g T mg
      · exact q.grants1 g mg
    · intro j g mg;fin_cases j
      · exact (fb g mg).trans q.second
      · exact q.grants2 g mg
      · exact val_erase_le _ (fun x=>(hp 2 x).le) g (S\T) mg
  exact ⟨board U,board W,(ok U u).1,(ok U u).2,(ok W w).1,(ok W w).2,rfl,rfl,fun e=>dif (congrFun e 1)⟩

theorem unique_high_raw_shortfall (v:Price) (hp:Positive v) {b:ℝ} (m:MaximalPotential v b)
    (X Y:Bills) (e:ExhaustivePair v X Y) (high:b<val (v 0) (X 0)) (one:Y 0≠X 0)
    (a c:ℝ) (ha:∀g∈X 0,val (v 1) ((X 0).erase g)≤a) (hc:∀g∈X 0,val (v 2) ((X 0).erase g)≤c)
    (r:TwoRow.RawFloor (v 1) (bankPool (X 0)) a) (s:TwoRow.RawFloor (v 2) (bankPool (X 0)) c) : False := by
  obtain ⟨U,W,fu,gu,fw,gw,uk,wk,ne⟩:=two_completions_high v hp m (X 0) high a c ha hc r s
  have force (Z:Bills) (f:Full Z) (p:EFX v Z) (z:Z 0=X 0) : Z=X :=
    (e.exhaust Z f p).resolve_right (fun h=>one ((congrFun h 0).symm.trans z))
  exact ne ((force U fu gu uk).trans (force W fw gw wk).symm)
end AllocationTheory.AllInventory
