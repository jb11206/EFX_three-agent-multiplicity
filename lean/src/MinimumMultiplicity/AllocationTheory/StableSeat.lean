import MinimumMultiplicity.AllocationTheory.FloorTrimBridge
import MinimumMultiplicity.AllocationTheory.FreshSeat

namespace AllocationTheory.AllInventory
open Finset
open AllocationTheory.CrossingScalar (Pays)
open AllocationTheory.FloorTrim (Cut)
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

def OnlyReceipts (v : Price) (Listed : Finset G → Prop) : Prop :=
  ∀ Z : Bills, Full Z → EFX v Z → ∀ i, Listed (Z i)

theorem paid_rival_at_exact_floor (v : Price) (p : Positive v) {b : ℝ}
    (max : MaximalPotential v b) (F D E : Finset G)
    (c : Cut univ F D E) (ef : val (v 0) F=b)
    (j : Agent) (j0 : j≠0) (jf : Pays (v j) E F) (jd : Pays (v j) E D)
    (Listed : Finset G → Prop) (known : OnlyReceipts v Listed)
    (excluding : ∀ K : Finset G, K⊆D → Listed K → val (v 0) K≤b) :
    val (v 0) D≤b := by
  by_contra! hd
  obtain ⟨Z,full,fair,i,d,gt⟩ :=
    expensive_exact_floor_displays v p max F D E c ef hd j j0 jf jd
  exact (not_lt_of_ge (excluding _ d (known Z full fair i))) gt

private theorem cut_full_support {F D E : Finset G} (c : Cut univ F D E) :
    Full (![F,D,E] : Bills) := by
  refine full_three F D E c.fd c.fe c.de ?_
  intro g
  have h : g∈F∪D∪E := by simp [c.full]
  rcases mem_union.mp h with h | h
  · rcases mem_union.mp h with m | m
    · exact Or.inl m
    · exact Or.inr (Or.inl m)
  · exact Or.inr (Or.inr h)

private theorem swap_rivals {W F D E : Finset G} (c : Cut W F D E) :
    Cut W F E D := by
  refine ⟨c.fe,c.fd,c.de.symm,?_⟩
  rw [Finset.union_right_comm,c.full]

theorem strict_stable_seat (v : Price) (p : Positive v) {b : ℝ}
    (max : MaximalPotential v b) (F D E : Finset G) (c : Cut univ F D E)
    (more : b<val (v 0) F) (ad : Accepts v 1 ![F,D,E] 1)
    (ae : Accepts v 2 ![F,D,E] 2) :
    EFX v (![F,D,E] : Bills) := by
  have capD : val (v 0) D≤b :=
    (strict_potential_cap v p max F D E (cut_full_support c) 2 (Or.inr rfl) ae).resolve_left (not_le_of_gt more)
  have ad' : Accepts v 1 ![F,E,D] 2 := by
    intro j g mg
    fin_cases j
    · exact ad 0 g mg
    · exact ad 2 g mg
    · exact ad 1 g mg
  have capE : val (v 0) E≤b :=
    (strict_potential_cap v p max F E D (cut_full_support (swap_rivals c)) 1 (Or.inl rfl) ad').resolve_left (not_le_of_gt more)
  have left : Accepts v 0 ![F,D,E] 0 := by
    apply favorite_accepts _ (fun i g => (p i g).le)
    intro j; fin_cases j
    · exact le_rfl
    · exact capD.trans more.le
    · exact capE.trans more.le
  intro i; fin_cases i
  · exact left
  · exact ad
  · exact ae

theorem stable_seat_with_catalogue (v : Price) (p : Positive v) {b : ℝ}
    (max : MaximalPotential v b) (F D E : Finset G) (c : Cut univ F D E)
    (atLeast : b≤val (v 0) F) (ad : Accepts v 1 ![F,D,E] 1)
    (ae : Accepts v 2 ![F,D,E] 2) (Listed : Finset G → Prop)
    (known : OnlyReceipts v Listed)
    (dBound : ∀ K : Finset G, K⊆D → Listed K → val (v 0) K≤b)
    (eBound : ∀ K : Finset G, K⊆E → Listed K → val (v 0) K≤b) :
    EFX v (![F,D,E] : Bills) := by
  rcases eq_or_lt_of_le atLeast with eq | lt
  · have d0 : val (v 0) D≤b :=
      paid_rival_at_exact_floor v p max F D E c eq.symm 2 (by decide) (ae 0) (ae 1) Listed known dBound
    have e0 : val (v 0) E≤b :=
      paid_rival_at_exact_floor v p max F E D (swap_rivals c) eq.symm 1 (by decide) (ad 0) (ad 2) Listed known eBound
    have left : Accepts v 0 ![F,D,E] 0 := by
      apply favorite_accepts _ (fun i g => (p i g).le)
      intro j; fin_cases j
      · exact le_rfl
      · exact d0.trans atLeast
      · exact e0.trans atLeast
    intro i;fin_cases i
    · exact left
    · exact ad
    · exact ae
  · exact strict_stable_seat v p max F D E c lt ad ae

end AllocationTheory.AllInventory
