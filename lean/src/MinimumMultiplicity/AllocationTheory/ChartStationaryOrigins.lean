import MinimumMultiplicity.AllocationTheory.ChartTicketCore
import MinimumMultiplicity.AllocationTheory.ChartMarkedPorts
import MinimumMultiplicity.AllocationTheory.UniqueDoubleBoard

namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

theorem QuotePair.flip {v : Price} {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) : QuotePair v b Y X :=
  ⟨c.pos,c.gen,c.fullY,c.fullX,c.fairY,c.fairX,c.max,
    fun i => (c.matched i).symm,fun Z hf he => (c.exclusive Z hf he).symm⟩

theorem quote_floor_attains (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (i : Agent) (a : FloorAlternate v i X (b i)) :
    AttainsQuote v i X (b i) := by
  obtain ⟨j,jn,ac,p,q⟩ := a
  exact ⟨j,jn,ac,le_antisymm
    (row_potential_ge_acceptable_pair v i (c.max i) X c.fullX c.fairX j jn ac)
    (le_min p q)⟩

theorem not_same_board_at_small_rigid_receipt (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (width : (X 0).card≤3)
    (miss1 : ∀ i, Y i≠X 1) (miss2 : ∀ i, Y i≠X 2)
    (n1 : 2≤(X 1).card) (n2 : 2≤(X 2).card)
    (h1 : FloorAlternate v 1 X (b 1)) (h2 : FloorAlternate v 2 X (b 2)) : False := by
  let r : Equiv.Perm Agent := Equiv.ofBijective ![1,2,0] (by decide)
  let w := rowPrice r v
  let Q : Bills := reorder X r
  let R : Bills := reorder Y r
  let x := b ∘ r
  have p : QuotePair w x Q R := c.labelling r
  have same : (![X 1,X 2,X 0] : Bills)=Q := by
    funext j
    fin_cases j <;> rfl
  have old : ExhaustivePair w (![X 1,X 2,X 0] : Bills) R := by
    rw [same]
    refine ⟨p.fullX,p.fairX,p.fullY,p.fairY,?_ ,p.exclusive⟩
    intro e
    have q := congrFun e (0:Agent)
    exact miss1 (r 0) q.symm
  have aa : AttainsQuote w 0 (![X 1,X 2,X 0] : Bills) (b 1) := by
    rw [same]
    exact quote_floor_attains w p 0 (row_alternate_relabel v r 0 X (b 1) h1)
  have ab : AttainsQuote w 1 (![X 1,X 2,X 0] : Bills) (b 2) := by
    rw [same]
    exact quote_floor_attains w p 1 (row_alternate_relabel v r 1 X (b 2) h2)
  have wide := unique_active_double_board_width w p.pos p.gen
    ((row_zero_is_maximal w (b 1)).mp (p.max 0)) (p.max 1)
    (X 1) (X 2) (X 0) R old (fun i => miss1 (r i)) (fun i => miss2 (r i))
    n1 n2 aa ab
  omega

theorem not_same_board_at_stationary_triple (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (width : (X 0).card=3)
    (miss1 : ∀ i, Y i≠X 1) (miss2 : ∀ i, Y i≠X 2)
    (n1 : 2≤(X 1).card) (n2 : 2≤(X 2).card)
    (h1 : FloorAlternate v 1 X (b 1)) (h2 : FloorAlternate v 2 X (b 2)) : False :=
  not_same_board_at_small_rigid_receipt v c width.le miss1 miss2 n1 n2 h1 h2

theorem opposite_actual_origins (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y)
    (noX : ¬ (FloorAlternate v 1 X (b 1) ∧ FloorAlternate v 2 X (b 2)))
    (noY : ¬ (FloorAlternate v 1 Y (b 1) ∧ FloorAlternate v 2 Y (b 2))) :
    (FloorAlternate v 1 X (b 1) ∧ FloorAlternate v 2 Y (b 2)) ∨
    (FloorAlternate v 1 Y (b 1) ∧ FloorAlternate v 2 X (b 2)) := by
  rcases c.matched 1 with q | q <;> rcases c.matched 2 with s | s
  · exact False.elim (noX ⟨q,s⟩)
  · exact Or.inl ⟨q,s⟩
  · exact Or.inr ⟨q,s⟩
  · exact False.elim (noY ⟨q,s⟩)

end AllocationTheory.AllInventory
