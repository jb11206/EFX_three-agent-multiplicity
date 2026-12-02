import MinimumMultiplicity.AllocationTheory.AssemblyPorts
import MinimumMultiplicity.AllocationTheory.PotentialRestriction
namespace AllocationTheory.Assembly
open ValuationTools.FiniteRepricing Incidence Finset

abbrev Board := A → Finset G
def Pair.board {v} (p: Pair v) (side:Bool) : Board := if side then packet p.Y else packet p.X

structure Marks {v : Market} (p : Pair v) where
  floor : A→ℝ
  side : A→Bool
  other : A→A
  away : ∀ i,other i≠i
  actual : ∀ i,AllInventory.MaximalPotential (AllInventory.rowPrice (Equiv.swap 0 i) v) (floor i)
  grant : ∀ i,AllInventory.Accepts v i (p.board (side i)) (other i)
  own : ∀ i,floor i≤AllInventory.val (v i) (p.board (side i) i)
  alt : ∀ i,floor i≤AllInventory.val (v i) (p.board (side i) (other i))

def MatchedOutput (v : Market) (i : A) :=
  ∃ b, AllInventory.MaximalPotential (AllInventory.rowPrice (Equiv.swap 0 i) v) b ∧
    ∃ Z : Board,AllInventory.Full Z ∧ AllInventory.EFX v Z ∧ AllInventory.FloorAlternate v i Z b

theorem marks_of_row_outputs {v : Market} (p : Pair v) (matched : ∀ i,MatchedOutput v i) :
    Nonempty (Marks p) := by
  classical
  have one (i:A) : ∃ (b:ℝ) (s:Bool) (j:A),j≠i ∧
      AllInventory.MaximalPotential (AllInventory.rowPrice (Equiv.swap 0 i) v) b ∧
      AllInventory.Accepts v i (p.board s) j ∧ b≤AllInventory.val (v i) (p.board s i) ∧
      b≤AllInventory.val (v i) (p.board s j) := by
    obtain ⟨b,max,Z,full,ef,j,ji,grant,own,alt⟩:=matched i
    rcases p.only_packets Z full ef with rfl|rfl
    · exact ⟨b,false,j,ji,max,grant,own,alt⟩
    · exact ⟨b,true,j,ji,max,grant,own,alt⟩
  choose b s j ji mx ac ow al using one
  exact ⟨⟨b,s,j,ji,mx,ac,ow,al⟩⟩

def MarkedPort (s:Sector) (B:Nat) := ∀ v : Market,StrongPricing.Bounded B v → ∀ p : Pair v, Marks p → Case s p → False

theorem mark_free {s : Sector} {B : Nat} (port : Port s B) : MarkedPort s B :=
  fun v bd p _ h=>port v bd p h

theorem exact_of_marked_ports (B : Nat) (bs : Sector→Nat) (common : ∀ s,bs s≤B)
    (matching : ∀ v : Market,StrongPricing.Bounded B v→∀p:Pair v,∀i,MatchedOutput v i)
    (ports : ∀ s,MarkedPort s (bs s)) : IsLeast (allCounts A G) 3 := by
  apply exact_of_no_pair B
  intro v bd p
  obtain ⟨m⟩:= marks_of_row_outputs p (matching v bd p)
  obtain ⟨s,h⟩:=case_exhaustive p
  exact ports s v (StrongPricing.bounded_mono (common s) bd) p m h

end AllocationTheory.Assembly
