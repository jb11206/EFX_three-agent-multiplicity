import MinimumMultiplicity.AllocationTheory.MarkedParcelStock
import MinimumMultiplicity.AllocationTheory.ExtendedMovingMask
import MinimumMultiplicity.AllocationTheory.ChartTicketCore

namespace AllocationTheory.AllInventory

open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

theorem attains_as_floor_alternate (v : Price) (b : Agent → ℝ) (X : Bills)
    (i : Agent) (a : AttainsQuote v i X (b i)) : FloorAlternate v i X (b i) := by
  obtain ⟨j,ij,p,eq⟩ := a
  exact ⟨j,ij,p,eq ▸ min_le_left _ _,eq ▸ min_le_right _ _⟩

theorem normalized_chart_quote_pair (v : Price) (hp : Positive v)
    (gen : ∀ i, DistinctRow (v i)) {X Y : Bills} {b : Agent → ℝ}
    (path : NoCommonPurePath v X Y b) : QuotePair v b X Y := by
  refine ⟨hp,gen,path.old.fullX,path.old.fullY,path.old.fairX,path.old.fairY,
    path.max,?_,path.old.exhaust⟩
  intro i
  fin_cases i
  · exact Or.inl (attains_as_floor_alternate v b X 0 path.att0)
  · exact Or.inl (attains_as_floor_alternate v b X 1 path.att1)
  · exact Or.inr (attains_as_floor_alternate v b Y 2 path.att2)

theorem normalized_path_sender_paid_leaf (v : Price) {X Y : Bills} {b : Agent → ℝ}
    (path : NoCommonPurePath v X Y b) : Accepts v 1 X 0 := by
  obtain ⟨i,ii,a,_⟩ := path.att1
  have e : i=0 := by
    fin_cases i
    · rfl
    · exact False.elim (ii rfl)
    · exact False.elim (path.raw.notTriangle ((bills_vector_cases X) ▸ a))
  exact e ▸ a

theorem arbitrary_accepting_slot_cap (v : Price) (hp : Positive v)
    (i j a c o : Agent) (neq : i ≠ j) (ac : a ≠ c) (ao : a ≠ o) (co : c ≠ o)
    (X : Bills) (full : Full X) {b : ℝ} (m : RowPotential v i b)
    (accept : Accepts v j X o) : val (v i) (X a) ≤ b ∨ val (v i) (X c) ≤ b := by
  by_contra! h
  obtain ⟨r,r0,r1⟩ := name_two_physical_rows a c ac
  have r2 : r 2=o := only_third a c o (r 2) ac ao co
    (fun e => (by decide : (2 : Agent) ≠ 0) (r.injective (e.trans r0.symm)))
    (fun e => (by decide : (2 : Agent) ≠ 1) (r.injective (e.trans r1.symm)))
  let s : Equiv.Perm Agent := Equiv.swap 0 i
  let w := rowPrice s v
  let Z := reorder X r
  have si : s 0=i := Equiv.swap_apply_left _ _
  have zz : (![X a,X c,X o] : Bills)=Z := by
    funext p
    fin_cases p
    · exact (congrArg X r0).symm
    · exact (congrArg X r1).symm
    · exact (congrArg X r2).symm
  have ff : Full (![X a,X c,X o] : Bills) := zz ▸ full_reorder _ full r
  have ij : s.symm j ≠ 0 := by
    intro e
    apply neq
    have e' : j=s 0 := by rw [←e,Equiv.apply_symm_apply]
    exact si.symm.trans e'.symm
  have paid : Accepts w (s.symm j) ![X a,X c,X o] 2 := by
    rw [zz]
    apply (accepts_reorder w (s.symm j) X r 2).mpr
    simpa only [Accepts,w,rowPrice,r2,Equiv.apply_symm_apply] using accept
  exact outsider_two_high_cap w (fun p => hp (s p)) m (X a) (X c) (X o)
    ff (s.symm j) ij paid (by simpa only [w,rowPrice,si] using h)

theorem partial_fresh_chart_impossible (v : Price) {X Y : Bills} {b : Agent → ℝ}
    (c : QuotePair v b X Y) (i : Agent) (Z : Bills)
    (disj : ∀ a d : Agent, a≠d → Disjoint (Z a) (Z d))
    (nonempty : ∀ a : Agent, a≠i → (Z a).Nonempty)
    (freshX : Z i ≠ X i) (freshY : Z i ≠ Y i)
    (high : b i < val (v i) (Z i))
    (pay : ∀ j≠i, Accepts v j Z j) : False := by
  obtain ⟨R,rf,rr,eq,_⟩ := complete_preserving_outsiders v c.pos i (c.max i)
    Z high disj nonempty pay
  rcases c.exclusive R rf rr with rfl | rfl
  · exact freshX eq.symm
  · exact freshY eq.symm

end AllocationTheory.AllInventory
