import MinimumMultiplicity.AllocationTheory.Unmatched.HighReceipt
import MinimumMultiplicity.AllocationTheory.FixedReceiptLaw
import MinimumMultiplicity.AllocationTheory.FreshSeat

namespace AllocationTheory.AllInventory.Unmatched

open Finset ValuationTools.FiniteRepricing
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Pay" => Agent → G → ℝ
local notation "B" => Agent → Finset G

theorem Stock.all_middle {v : Pay} {X : B} (s : Stock v X) (pos : Positive v)
    (few : ¬3≤count v) {Y : B} (fy : Full Y) (ey : EFX v Y) : Y 0=X 1 := by
  by_contra no
  exact few (three_of_outside_middle v _ (s.middle pos) Y fy ey no)

theorem Stock.raw_gt {v : Pay} {X : B} (s : Stock v X) (pos : Positive v)
    (i : Agent) (oi : i≠0) :
    val (v i) (X 0)<val (v i) (X 2) ∧ val (v i) (X 1)<val (v i) (X 2) := by
  obtain ⟨g,t,d,e⟩ := terminal_data v pos X s.adm s.ordered s.maximal s.fail
  have aux {a : Agent} {h : G} (m : TerminalData v X a h) :
      val (v a) (X 0)<val (v a) (X 2) ∧ val (v a) (X 1)<val (v a) (X 2) := by
    have le := val_erase_le (v a) (fun x => (pos a x).le) h (X 2) m.mem
    exact ⟨m.overP.trans_le le,m.overQ.trans_le le⟩
  fin_cases i
  · contradiction
  · exact aux d
  · exact aux e

theorem full_same_two {U V : B} (fu : Full U) (fv : Full V) {a b : Agent}
    (ne : a≠b) (ea : U a=V a) (eb : U b=V b) : U=V := by
  have sub (S T : B) (fs : Full S) (ft : Full T) (ca : S a=T a) (cb : S b=T b)
      (j : Agent) : S j⊆T j := by
    intro g m
    by_cases ja : j=a
    · simpa [ja,ca] using m
    by_cases jb : j=b
    · simpa [jb,cb] using m
    obtain ⟨i,mi,_⟩ := ft.2 g (mem_univ _)
    by_cases ia : i=a
    · exact False.elim (ja (full_owner_unique S fs m (by simpa [ia,←ca] using mi)))
    by_cases ib : i=b
    · exact False.elim (jb (full_owner_unique S fs m (by simpa [ib,←cb] using mi)))
    have eq : i=j := by fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all
    simpa [eq] using mi
  funext j
  exact Subset.antisymm (sub _ _ fu fv ea eb j) (sub _ _ fv fu ea.symm eb.symm j)

theorem Stock.external_matched {v : Pay} {X : B} (s : Stock v X) (pos : Positive v)
    (gen : ∀ i, DistinctRow (v i)) (few : ¬3≤count v) {i : Agent} (oi : i≠0) :
    ∃ b, MaximalPotential (rowPrice (Equiv.swap 0 i) v) b ∧
      ∃ Y : B, Full Y ∧ EFX v Y ∧ FloorAlternate v i Y b := by
  classical
  let r := Equiv.swap (0:Agent) i
  let w := rowPrice r v
  have ri : r 0=i := Equiv.swap_apply_left ..
  obtain ⟨b,max,h|⟨Q,_,pair⟩⟩ := maximal_priced_dichotomy w
    (fun j => pos (r j)) (gen (r 0))
  · obtain ⟨Z,fz,ez,j,nj,acc,own,other⟩ := h
    let Y := reorder Z r.symm
    refine ⟨b,max,Y,full_reorder _ fz _,fair_back v r ez,r j,?_,?_,?_,?_⟩
    · intro same;exact nj (r.injective (same.trans ri.symm))
    · apply (accepts_reorder v i Z r.symm (r j)).mpr
      simpa only [Equiv.symm_apply_apply,Accepts,w,rowPrice,ri] using acc
    · simpa only [Y,reorder,←ri,Equiv.symm_apply_apply,w,rowPrice] using own
    · simpa only [Y,reorder,Equiv.symm_apply_apply,w,rowPrice,ri] using other
  · obtain ⟨U,V,fu,eu,fv,ev,uq,vq,uv⟩ := pair
    have back := pair_back v r (0:Agent) (show PairAt w 0 from
      ⟨U,V,fu,eu,fv,ev,uq.trans vq.symm,uv⟩)
    rw [ri] at back
    obtain ⟨L,M,fl,el,fm,em,li,lm⟩ := back
    exact False.elim (lm (full_same_two fl fm oi.symm
      ((s.all_middle pos few fl el).trans (s.all_middle pos few fm em).symm) li))

private theorem total {Y : B} (fy : Full Y) (w : G → ℝ) :
    val w (Y 0)+val w (Y 1)+val w (Y 2)=val w univ := by
  have all : Y 0 ∪ Y 1 ∪ Y 2=univ := by ext x;simpa using full_cover Y fy x
  have pq := full_disjoint Y fy (show (0:Agent)≠1 by decide)
  have pr := full_disjoint Y fy (show (0:Agent)≠2 by decide)
  have qr := full_disjoint Y fy (show (1:Agent)≠2 by decide)
  rw [←val_union _ _ _ pq,←val_union _ _ _ (disjoint_union_left.mpr ⟨pr,qr⟩),all]

theorem Stock.external_budget {v : Pay} {X : B} (s : Stock v X) (pos : Positive v)
    (gen : ∀ i, DistinctRow (v i)) (few : ¬3≤count v) {i : Agent} (oi : i≠0) :
    ∃ b, MaximalPotential (rowPrice (Equiv.swap 0 i) v) b ∧ b<val (v i) (X 2) := by
  obtain ⟨b,max,Y,fy,ey,j,ji,_,a,c⟩ := s.external_matched pos gen few oi
  refine ⟨b,max,?_⟩
  have rq := s.raw_gt pos i oi
  have eq := s.all_middle pos few fy ey
  have tot := (total s.adm.1 (v i)).trans (total fy (v i)).symm
  rw [eq] at tot
  by_cases zero : j=0
  · rw [zero,eq] at c; exact c.trans_lt rq.2
  have which : (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) := by
    fin_cases i <;> fin_cases j <;> simp_all
  rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith [rq.1]

end AllocationTheory.AllInventory.Unmatched
