import MinimumMultiplicity.AllocationTheory.MovingChartLicences

namespace AllocationTheory.AllInventory

open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

theorem distinct_atom_price (w : G → ℝ) (gen : DistinctRow w)
    (x y : G) (ne : x≠y) : w x ≠ w y := by
  intro eq
  have v : val w ({x} : Finset G)=val w ({y} : Finset G) := by simpa [val] using eq
  have sx : ({x}:Finset G)=({y}:Finset G) := gen v
  exact ne (mem_singleton.mp (sx ▸ mem_singleton_self x))

theorem normalized_rigid_minimum_signs (v : Price)
    (genC : DistinctRow (v 2))
    {X Y : Bills} {b : Agent → ℝ} (path : NoCommonPurePath v X Y b)
    (q : G) (qm : Cheapest (v 2) (X 2) q) :
    (∀ x∈X 0, v 0 q < v 0 x) ∧
    (∀ x∈X 0, val (v 2) ((X 0).erase x) + v 2 q ≤ val (v 2) ((X 2).erase q)) := by
  obtain ⟨q0,qQ,qh,l,r⟩ := path.raw.rigidMin
  have m := min_atom_of_max_head (v 2) (X 2) q0 qQ qh q qm.1
  have e : q=q0 := by
    by_contra diff
    exact distinct_atom_price (v 2) genC q q0 diff (le_antisymm (qm.2 q0 qQ) m)
  subst q0
  exact ⟨l,r⟩

theorem normalized_crossed_rigid_debt (v : Price) (hp : Positive v)
    {X Y : Bills} {b : Agent → ℝ} (path : NoCommonPurePath v X Y b)
    (q : G) (qm : Cheapest (v 2) (X 2) q) :
    ∃ p∈X 1, val (v 2) ((X 2).erase q) <
      val (v 2) ((X 1).erase p) + v 2 q := by
  let F := X 0
  let P := X 1
  let Q := X 2
  have vec : (![F,P,Q] : Bills)=X := bills_vector_cases X
  have old : ExhaustivePair v (![F,P,Q] : Bills) Y := vec ▸ path.old
  obtain ⟨a,ma⟩ := max_physical_head_exists (v 2) P
    (nonempty_receipts v hp X path.old.fullX path.old.fairX 1)
  obtain ⟨p,pp,pe⟩ := ma.1
  have qr := cheapest_gives_max_physical_head (v 2) Q q qm
  have z := normalized_path_leaf_paid_Q v path
  have fp : val (v 0) P < b 0 := by
    have low := nonaccepted_below_accepted_pair v X 0 2 1 (path.old.fairX 0) z path.no01
    change val (v 0) P < min (val (v 0) F) (val (v 0) Q) at low
    rwa [min_eq_right path.raw.leafStrict.le,←path.raw.exactA] at low
  have hi : b 0 ≤ val (v 0) F :=
    path.raw.exactA.trans_le path.raw.leafStrict.le
  let p' : MaxPhysicalHead (v 2) P (val (v 2) (P.erase p)) := pe.symm ▸ ma
  have e := crossed_rigid_fee_from_donation v hp (normalized_path_primary_zero v path)
    F P Q Y old (fun i h => path.none 0 i h.symm)
    hi fp (vec ▸ path.rigid) q qm.1 qr p'
  exact ⟨p,pp,e⟩

theorem normalized_outsider_swap_debit (v : Price) (hp : Positive v)
    {X Y : Bills} {b : Agent → ℝ} (path : NoCommonPurePath v X Y b)
    (p q : G) (pP : p∈X 1) (qQ : q∈X 2) (pn : ((X 1).erase p).Nonempty)
    (qn : ((X 2).erase q).Nonempty) (cheap : v 2 q≤v 2 p)
    {h : ℝ} (hh : MaxPhysicalHead (v 1) (X 0) h)
    (low : val (v 1) (X 1∪X 2) < 2*h) :
    val (v 1) (insert q ((X 1).erase p)) < h := by
  by_contra! pay
  let F := X 0
  let P := X 1
  let Q := X 2
  let U := insert q (P.erase p)
  let V := insert p (Q.erase q)
  have old : Full (![F,P,Q] : Bills) := (bills_vector_cases X) ▸ path.old.fullX
  have pq := full_disjoint X path.old.fullX (i:=1) (j:=2) (by decide)
  have qc := physical_single_swap_cross P Q pq p q pP qQ pn qn
  have full : Full (![F,U,V] : Bills) :=
    full_from_bank_pool qc.separate (qc.full.trans (bank_pool_old_complement F P Q old))
  have aSum : val (v 1) U + val (v 1) V = val (v 1) (P∪Q) := by
    rw [←qc.full]
    exact (sum_union qc.separate).symm
  have vCheap : val (v 1) V < h := by
    change h≤val (v 1) U at pay
    linarith
  have payB : Accepts v 1 ![F,U,V] 1 := by
    have n := fun g => (hp 1 g).le
    intro i g hg;fin_cases i
    · exact (hh.2 g hg).trans pay
    · exact val_erase_le _ n _ _ hg
    · exact (val_erase_le _ n _ _ hg).trans (vCheap.le.trans pay)
  have pO : p ∉ Q := fun h => disjoint_left.mp pq pP h
  have qO : q ∉ P := fun h => disjoint_left.mp pq h qQ
  have more : val (v 2) Q ≤ val (v 2) V := by
    change val (v 2) Q ≤ val (v 2) (insert p (Q.erase q))
    rw [erase_substitute_total _ _ _ _ qQ pO]
    linarith
  have payC : Accepts v 2 ![F,U,V] 2 := by
    have n := fun g => (hp 2 g).le
    intro i g hg;fin_cases i
    · exact (path.old.fairX 2 0 g hg).trans more
    · exact (cheaper_replace_preserves_heads (v 2) P Q p q pP qO cheap
        (path.old.fairX 2 1) g hg).trans more
    · exact val_erase_le _ n _ _ hg
  have Fstrict : b 0 < val (v 0) F := path.raw.exactA.trans_lt path.raw.leafStrict
  have ef := strict_crossing_bank_lifts v hp (normalized_path_primary_zero v path)
    F U V full Fstrict payB payC
  rcases path.old.exhaust _ full ef with e | e
  · have eq : U=P := congrFun e 1
    exact qO (eq ▸ mem_insert_self _ _)
  · exact path.none 0 0 (congrFun e 0)

end AllocationTheory.AllInventory
