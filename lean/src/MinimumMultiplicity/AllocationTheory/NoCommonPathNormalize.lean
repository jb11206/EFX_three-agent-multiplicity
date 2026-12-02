import MinimumMultiplicity.AllocationTheory.NoCommonTriple

namespace AllocationTheory.AllInventory

open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

def sideBoard (X Y : Bills) (flip : Bool) : Bills := if flip then Y else X

structure NoCommonPurePath (v : Price) (X Y : Bills) (b : Agent → ℝ) : Prop where
  old : ExhaustivePair v X Y
  none : NoCommonPackets X Y
  max : ∀ i, MaximalPotential (rowPrice (Equiv.swap 0 i) v) (b i)
  att0 : AttainsQuote v 0 X (b 0)
  att1 : AttainsQuote v 1 X (b 1)
  att2 : AttainsQuote v 2 Y (b 2)
  no01 : ¬Accepts v 0 X 1
  rigid : RigidOn v 2 X
  raw : ActualDoublePathCash v (X 0) (X 1) (X 2) (b 0) (b 1)

theorem normalize_no_common_pure_path (v : Price) (hp : Positive v)
    (gen : ∀ i, DistinctRow (v i)) {X Y : Bills}
    (pair : ExhaustivePair v X Y) (noc : NoCommonPackets X Y)
    (nx : ∀ i, 2 ≤ (X i).card) (ny : ∀ i, 2 ≤ (Y i).card) :
    ∃ (flip : Bool) (r : Equiv.Perm Agent) (b : Agent → ℝ),
      NoCommonPurePath (rowPrice r v)
        (reorder (sideBoard X Y flip) r) (reorder (sideBoard X Y (!flip)) r) b := by
  classical
  obtain ⟨b,mb,split,_,_⟩ := no_common_quote_split hp gen pair noc
  have cov (i : Agent) : AttainsQuote v i X (b i) ∨ AttainsQuote v i Y (b i) := by
    by_cases yy : AttainsQuote v i Y (b i)
    · exact Or.inr yy
    · exact Or.inl ((split i).mpr yy)
  have pay {U V : Bills} (old : ExhaustivePair v U V) (no : NoCommonPackets U V)
      (nu : ∀ i, 2 ≤ (U i).card)
      (cv : ∀ i, AttainsQuote v i U (b i) ∨ AttainsQuote v i V (b i))
      (i j : Agent) (ne : i ≠ j) (aa : AttainsQuote v i U (b i))
      (ab : AttainsQuote v j U (b j)) :
      ∃ (r : Equiv.Perm Agent),
        NoCommonPurePath (rowPrice r v) (reorder U r) (reorder V r) (fun i => b (r i)) := by
    have form (r : Equiv.Perm Agent)
        (a0 : AttainsQuote v (r 0) U (b (r 0)))
        (a1 : AttainsQuote v (r 1) U (b (r 1)))
        (nb : ¬Accepts v (r 0) U (r 1)) :
        NoCommonPurePath (rowPrice r v) (reorder U r) (reorder V r) (fun i => b (r i)) := by
      let w := rowPrice r v
      let W := reorder U r
      let W' := reorder V r
      have op : ExhaustivePair w W W' := old.relabel r
      have nn : NoCommonPackets W W' := fun i j h => no (r i) (r j) h
      have ma (i : Agent) : MaximalPotential (rowPrice (Equiv.swap 0 i) w) (b (r i)) := by
        have eq : rowPrice ((Equiv.swap 0 i).trans r) v =
          rowPrice (Equiv.swap 0 i) w := rfl
        exact eq ▸ maximal_same_primary_reorder v (Equiv.swap 0 (r i))
          ((Equiv.swap 0 i).trans r) (by simp) (mb (r i))
      have mark0 := (attains_all_rows_relabel v r U 0 _).mpr a0
      have mark1 := (attains_all_rows_relabel v r U 1 _).mpr a1
      have no01 : ¬Accepts w 0 W 1 :=
        fun yes => nb ((rigid_accepts_row_rename v r U 0 1).mp yes)
      have rig : RigidOn w 2 W := by
        intro a ha yes
        apply no_common_three_flexible (fun i => hp (r i)) op nn
        intro t; fin_cases t
        · exact attains_flexible mark0
        · exact attains_flexible mark1
        · exact ⟨a,ha,yes⟩
      have mark2 : AttainsQuote w 2 W' (b (r 2)) := by
        rcases cv (r 2) with z | z
        · obtain ⟨i,ii,paid⟩ := attains_flexible ((attains_all_rows_relabel v r U 2 _).mpr z)
          exact False.elim (rig i ii paid)
        · exact (attains_all_rows_relabel v r V 2 _).mpr z
      have m0eq : rowPrice (Equiv.swap 0 0) w = w := by
        funext i g
        simp [rowPrice]
      have mx : MaximalPotential w (b (r 0)) := m0eq ▸ ma 0
      let F := W 0
      let P := W 1
      let Q := W 2
      have same : (![F,P,Q] : Bills)=W := bills_vector_cases W
      have deep := actual_double_path_cash w (fun i => hp (r i)) (gen (r 1))
        mx (ma 1) F P Q W' (same ▸ op) (fun i h => nn 0 i h.symm)
        (fun i h => nn 1 i h.symm) (nu (r 0)) (same ▸ mark0) (same ▸ mark1)
        (fun h => no01 (same ▸ h)) (same ▸ rig)
      exact ⟨op,nn,ma,mark0,mark1,mark2,no01,rig,deep⟩
    obtain ⟨r,r0,r1⟩ := name_two_physical_rows i j ne
    by_cases aij : Accepts v i U j
    · have aji : ¬Accepts v j U i := fun yes =>
        no_common_reciprocal hp old no i j ne aij yes
      let s : Equiv.Perm Agent := (Equiv.swap 0 1).trans r
      have s0 : s 0=j := r1
      have s1 : s 1=i := r0
      refine ⟨s,form s (s0.symm ▸ ab) (s1.symm ▸ aa) ?_⟩
      simpa only [s0,s1] using aji
    · refine ⟨r,form r (r0.symm ▸ aa) (r1.symm ▸ ab) ?_⟩
      simpa only [r0,r1] using aij
  rcases one_board_has_two_labels _ _ cov with ⟨i,j,ne,a,c⟩ | ⟨i,j,ne,a,c⟩
  · obtain ⟨r,yes⟩ := pay pair noc nx cov i j ne a c
    exact ⟨false,r,fun i => b (r i),yes⟩
  · obtain ⟨r,yes⟩ := pay pair.swap (fun i j h => noc j i h.symm) ny
      (fun i => (cov i).symm) i j ne a c
    exact ⟨true,r,fun i => b (r i),yes⟩

end AllocationTheory.AllInventory
