import MinimumMultiplicity.Stationary.MinimalTop
import MinimumMultiplicity.Stationary.OneLow
import MinimumMultiplicity.AllocationTheory.ObserverExchange

namespace AllocationTheory.AllInventory.Unmatched
open Finset ValuationTools.FiniteRepricing
variable {k:Nat}
local notation "G" => Fin (k+3)
local notation "Price" => Agent → G → ℝ
local notation "Bills" => Agent → Finset G

private theorem low_right {v:Price} {X:Bills} (s:Stock v X) (pos:Positive v)
    (gen:∀i,DistinctRow (v i)) (few:¬3≤count v)
    {g z:G} (d1:TerminalData v X 1 g) (d2:TerminalData v X 2 z) (low:LowHead v X 2 z):False:=by
  obtain ⟨p,pm,mixed,all⟩:=s.low_pivot pos (show (2:Agent)≠0 by decide) d2 low
  exact s.minimal_top_exit pos gen few d1 d2 pm mixed all (s.one_reserve_cap pos few d1 d2)

theorem Stock.three_of_unmatched {v:Price} {X:Bills} (s:Stock v X) (pos:Positive v)
    (gen:∀i,DistinctRow (v i)):3≤count v:=by
  by_contra few
  obtain ⟨g,z,d1,d2⟩:=terminal_data v pos X s.adm s.ordered s.maximal s.fail
  rcases s.one_low pos few d1 d2 with la|lb
  · let w:=rowPrice flip12 v
    have sw:Stock w X:=⟨(flip12_admissible v X).mpr s.adm,s.ordered,
      fun W a=> s.maximal W ((flip12_admissible v W).mp a),fun h=>s.fail (flip12_matching v X h)⟩
    have w1:TerminalData w X 1 z:=⟨d2.mem,d2.least,d2.overP,d2.overQ,d2.move⟩
    have w2:TerminalData w X 2 g:=⟨d1.mem,d1.least,d1.overP,d1.overQ,d1.move⟩
    exact low_right sw (fun i=>pos (flip12 i)) (fun i=>gen (flip12 i)) (fun ge=>few (ge.trans (count_back v flip12))) w1 w2 la
  · exact low_right s pos gen few d1 d2 lb

theorem floor_represented_of_few (v:Price) (pos:Positive v) (gen:∀i,DistinctRow (v i)) (few:¬3≤count v):
    ∃ b,MaximalPotential v b ∧ ∃Y:Bills,Full Y ∧ EFX v Y ∧ FloorAlternate v 0 Y b:=by
  obtain ⟨X,hX,_,xy,top⟩:=maximal_admissible_ordered v pos (gen 0)
  have mat:MatchingPattern (fun i j=>Accepts v i X j):=by
    by_contra fail
    exact few ((show Stock v X from ⟨hX,xy,top,fail⟩).three_of_unmatched pos gen)
  exact ⟨potential v X,⟨X,hX,rfl,top⟩,matched_at_potential v X hX mat⟩

end AllocationTheory.AllInventory.Unmatched
