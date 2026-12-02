import MinimumMultiplicity.AllocationTheory.ChartMarkedPorts
import MinimumMultiplicity.AllocationTheory.MarkedPorts
namespace AllocationTheory.Assembly
open ValuationTools.FiniteRepricing Incidence Finset

theorem Marks.quote_pair {v : Market} {p : Pair v} (m : Marks p) :
    AllInventory.QuotePair v m.floor (packet p.X) (packet p.Y) := by
  refine ⟨p.positive,p.generic,packet_full p.X,packet_full p.Y,
    packet_efx (fun i g => (p.positive i g).le) p.oldX,
    packet_efx (fun i g => (p.positive i g).le) p.oldY,m.actual,?_,p.only_packets⟩
  intro i
  have mark : AllInventory.FloorAlternate v i (p.board (m.side i)) (m.floor i) :=
    ⟨m.other i,m.away i,m.grant i,m.own i,m.alt i⟩
  cases h : m.side i
  · exact Or.inl (by simpa [Pair.board,h] using mark)
  · exact Or.inr (by simpa [Pair.board,h] using mark)

end AllocationTheory.Assembly
