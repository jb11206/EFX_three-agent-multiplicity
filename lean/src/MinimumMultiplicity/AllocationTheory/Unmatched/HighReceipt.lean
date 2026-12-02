import MinimumMultiplicity.AllocationTheory.Unmatched.Stock

namespace AllocationTheory.AllInventory.Unmatched

open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Pay" => Agent → G → ℝ
local notation "B" => Agent → Finset G

theorem cap3 {v : Pay} (pos : Positive v) {b : ℝ} (max : MaximalPotential v b)
    {Y : B} (fy : Full Y) {i j a c : Agent} (oi : i≠0)
    (ac : a≠c) (aj : a≠j) (cj : c≠j) (paid : Accepts v i Y j) :
    val (v 0) (Y a) ≤ b ∨ val (v 0) (Y c) ≤ b := by
  let p : Equiv.Perm Agent := Equiv.ofBijective ![a,c,j] (by
    fin_cases a <;> fin_cases c <;> fin_cases j <;> first | contradiction | decide)
  have f := full_reorder Y fy p
  have eq : reorder Y p = ![Y a,Y c,Y j] := by funext l;fin_cases l <;> rfl
  rw [eq] at f
  have acc : Accepts v i ![Y a,Y c,Y j] 2 := by
    intro l g m
    fin_cases l
    · exact paid a g m
    · exact paid c g m
    · exact paid j g m
  have h := two_high_excluded v pos max _ _ _ f i oi acc
  by_contra! no
  exact h no

private theorem padded_accept {v : Pay} (pos : Positive v) {Y : B}
    {i j : Agent} (ij : i≠j) {g : G} (gj : g∈Y j)
    (acc : Accepts v i Y i) :
    Accepts v i (movePacket Y i j g) i := by
  classical
  intro q h mh
  simp only [movePacket,if_pos] at *
  have rise : val (v i) (Y i)≤val (v i) (insert g (Y i)) :=
    val_mono _ (fun x => (pos i x).le) (subset_insert _ _)
  by_cases qi : q=i
  · subst q;simpa using val_erase_le (v i) (fun x => (pos i x).le) h (insert g (Y i)) (by simpa using mh)
  · by_cases qj : q=j
    · subst q
      simp only [if_neg ij.symm,if_pos] at mh ⊢
      exact (val_erase_le _ (fun x => (pos i x).le) _ _ mh).trans ((acc j g gj).trans rise)
    · simp only [if_neg qi,if_neg qj] at mh ⊢
      exact (acc q h mh).trans rise

theorem high_full {v : Pay} (pos : Positive v) {b : ℝ} (max : MaximalPotential v b)
    {Y : B} (fy : Full Y) (high : b<val (v 0) (Y 0))
    (l : Accepts v 1 Y 1) (r : Accepts v 2 Y 2) : EFX v Y := by
  have heads (i j : Agent) (oi : i≠0) (oj : j≠0) (ij : i≠j)
      (acc : Accepts v i Y i) (g : G) (hg : g∈Y j) :
      val (v 0) ((Y j).erase g)≤b := by
    let W := movePacket Y i j g
    have fw : Full W := movePacket_partition univ Y fy i j ij g hg
    have paid : Accepts v i W i := padded_accept pos ij hg acc
    have h := cap3 pos max fw oi oj.symm oi.symm ij.symm paid
    dsimp [W,movePacket] at h
    simpa [oi.symm,oj.symm,ij.symm,not_le_of_gt high] using h
  intro i j g hg
  fin_cases i
  · fin_cases j
    · exact val_erase_le _ (fun x => (pos 0 x).le) _ _ hg
    · exact (heads 2 1 (by decide) (by decide) (by decide) r g hg).trans high.le
    · exact (heads 1 2 (by decide) (by decide) (by decide) l g hg).trans high.le
  · exact l j g hg
  · exact r j g hg

theorem Stock.high_ticket {v : Pay} {X : B} (s : Stock v X) (pos : Positive v)
    {Y : B} (fy : Full Y) (out : Y 0≠X 1)
    (left : Accepts v 1 Y 1) (right : Accepts v 2 Y 2)
    (few : ¬3≤ValuationTools.FiniteRepricing.count v) :
    val (v 0) (Y 0)≤val (v 0) (X 0) := by
  by_contra! high
  exact few (three_of_outside_middle v (X 1) (s.middle pos) Y fy
    (high_full pos s.floor fy high left right) out)

private theorem full_sum {Y : B} (fy : Full Y) (w : G → ℝ) :
    val w (Y 0)+val w (Y 1)+val w (Y 2)=val w univ := by
  have all : Y 0 ∪ Y 1 ∪ Y 2=univ := by
    ext x;simpa using full_cover Y fy x
  have pq := full_disjoint Y fy (show (0:Agent)≠1 by decide)
  have pr := full_disjoint Y fy (show (0:Agent)≠2 by decide)
  have qr := full_disjoint Y fy (show (1:Agent)≠2 by decide)
  rw [←val_union _ _ _ pq,←val_union _ _ _ (disjoint_union_left.mpr ⟨pr,qr⟩),all]

theorem Stock.raw_tail {v : Pay} {X : B} (s : Stock v X) (pos : Positive v) :
    val (v 0) (X 2)≤val (v 0) (X 0) := by
  obtain ⟨Y,_,fy,ey,_,_,mid,_,_⟩ := s.middle pos
  have h1 := cap3 pos s.floor fy (show (2:Agent)≠0 by decide)
    (show (0:Agent)≠1 by decide) (by decide) (by decide) (ey 2)
  have h2 := cap3 pos s.floor fy (show (1:Agent)≠0 by decide)
    (show (0:Agent)≠2 by decide) (by decide) (by decide) (ey 1)
  have no : ¬val (v 0) (Y 0)≤val (v 0) (X 0) := by rw [mid];exact not_le_of_gt s.ordered
  have a := h1.resolve_left no
  have b := h2.resolve_left no
  have tot := (full_sum s.adm.1 (v 0)).trans (full_sum fy (v 0)).symm
  rw [mid] at tot
  linarith

end AllocationTheory.AllInventory.Unmatched
