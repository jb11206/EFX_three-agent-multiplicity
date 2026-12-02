import MinimumMultiplicity.Stationary.NoUnmatched
import MinimumMultiplicity.AllocationTheory.ChartQuote
import MinimumMultiplicity.AllocationTheory.TwoMarksNormalize

namespace InventoryTheorem
open Finset ValuationTools.FiniteRepricing AllocationTheory AllocationTheory.AllInventory

theorem quote_pair_of_few {k:Nat} {v:Agent → Fin (k+3) → ℝ}
    (pos:AllInventory.Positive v) (gen:∀ i,DistinctRow (v i))
    {X Y:Agent → Finset (Fin (k+3))} (e:ExhaustivePair v X Y)
    (few:¬3≤count v) : ∃ b:Agent → ℝ, QuotePair v b X Y := by
  classical
  have one (i:Agent):∃ b:ℝ, RowPotential v i b ∧
      (FloorAlternate v i X b ∨ FloorAlternate v i Y b) := by
    let r:=Equiv.swap (0:Agent) i
    let w:=rowPrice r v
    have q:=e.relabel r
    obtain ⟨b,m,Z,fz,ez,a⟩ := Unmatched.floor_represented_of_few w
      (fun t=>pos (r t)) (fun t=>gen (r t)) (fun ge=>few (ge.trans (AllInventory.count_back v r)))
    refine ⟨b,m,?_⟩
    have transport (W: Agent → Finset (Fin (k+3)))
        (h:FloorAlternate w 0 (reorder W r) b):FloorAlternate v i W b := by
      have ri:r 0=i:=Equiv.swap_apply_left ..
      obtain ⟨j,ne,ok,lo,alt⟩:=h
      rw [←ri]
      exact ⟨r j,fun b=>ne (r.injective b),
        (accepts_reorder v (r 0) W r j).mp ok,lo,alt⟩
    rcases q.exhaust Z fz ez with old|old
    · exact Or.inl (transport X (old ▸ a))
    · exact Or.inr (transport Y (old ▸ a))
  choose b mx paid using one
  exact ⟨b,pos,gen,e.fullX,e.fullY,e.fairX,e.fairY,mx,paid,e.exhaust⟩
end InventoryTheorem
