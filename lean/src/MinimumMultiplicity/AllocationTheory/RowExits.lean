import MinimumMultiplicity.AllocationTheory.RowContradiction

namespace AllocationTheory.Incidence
open ValuationTools.FiniteRepricing
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def rowPacket0 : List RowReceipt := [
  ⟨19638,16118,0,[(0,3),(0,7),(0,8),(0,8),(1,6),(2,2)],[0,0,2,0,0,2,2,2,1]⟩,
  ⟨19638,9557,1,[(0,1),(0,5),(1,4),(2,0)],[0,0,2,0,0,2,2,3,0]⟩,
  ⟨19638,18296,0,[(0,7),(0,7),(0,8),(0,8),(1,6),(2,3)],[0,0,2,0,1,1,2,1,2]⟩,
  ⟨19638,16109,0,[(0,7),(0,8),(0,8),(1,6),(2,3)],[0,0,2,0,1,1,2,2,1]⟩,
  ⟨19638,9548,0,[(0,7),(0,8),(1,6),(2,3)],[0,0,2,0,1,1,2,3,0]⟩,
  ⟨19638,15380,0,[(0,8),(0,8),(1,7),(2,3)],[0,0,2,0,1,1,3,1,1]⟩,
  ⟨19638,8819,0,[(0,8),(1,7),(2,3)],[0,0,2,0,1,1,3,2,0]⟩,
  ⟨19638,6632,0,[(1,8),(2,3)],[0,0,2,0,1,1,4,1,0]⟩]
private theorem rowPacket0_ok : rowPacket0.all RowReceipt.check=true := by decide

def rowPacket1 : List RowReceipt := [
  ⟨19557,8981,0,[(0,4),(0,8),(1,7),(2,3)],[0,0,2,0,1,2,2,2,0]⟩,
  ⟨19557,6794,0,[(0,4),(1,8),(2,3)],[0,0,2,0,1,2,3,1,0]⟩,
  ⟨19638,18998,0,[(0,7),(0,7),(0,8),(0,8),(1,6),(2,6)],[0,0,2,0,2,0,2,0,3]⟩,
  ⟨19638,18269,0,[(0,7),(0,8),(0,8),(1,6),(2,7)],[0,0,2,0,2,0,2,1,2]⟩,
  ⟨19638,16082,0,[(0,7),(0,8),(1,6),(2,8)],[0,0,2,0,2,0,2,2,1]⟩,
  ⟨19638,17540,0,[(0,8),(0,8),(1,7),(2,7)],[0,0,2,0,2,0,3,0,2]⟩,
  ⟨19638,15353,0,[(0,8),(1,7),(2,8)],[0,0,2,0,2,0,3,1,1]⟩,
  ⟨19638,13166,0,[(1,8),(2,8)],[0,0,2,0,2,0,4,0,1]⟩]
private theorem rowPacket1_ok : rowPacket1.all RowReceipt.check=true := by decide

def rowPacket2 : List RowReceipt := [
  ⟨19557,15515,0,[(0,8),(0,8),(1,7),(2,4)],[0,0,2,0,2,1,2,1,1]⟩,
  ⟨19557,8954,0,[(0,8),(1,7),(2,4)],[0,0,2,0,2,1,2,2,0]⟩,
  ⟨19557,13328,0,[(0,8),(1,8),(2,4)],[0,0,2,0,2,1,3,0,1]⟩,
  ⟨19557,6767,0,[(1,8),(2,4)],[0,0,2,0,2,1,3,1,0]⟩,
  ⟨19557,17621,0,[(0,8),(0,8),(1,7),(2,7)],[0,0,2,0,3,0,2,0,2]⟩,
  ⟨19557,15434,0,[(0,8),(1,7),(2,8)],[0,0,2,0,3,0,2,1,1]⟩,
  ⟨19557,13247,0,[(1,8),(2,8)],[0,0,2,0,3,0,3,0,1]⟩,
  ⟨19314,7172,0,[(1,8),(2,5)],[0,0,2,0,3,1,2,1,0]⟩]
private theorem rowPacket2_ok : rowPacket2.all RowReceipt.check=true := by decide

def rowPacket3 : List RowReceipt := [
  ⟨19314,13490,0,[(1,8),(2,8)],[0,0,2,0,4,0,2,0,1]⟩,
  ⟨19638,18476,1,[(0,7),(0,8),(1,4),(2,4)],[0,0,2,2,0,0,1,2,2]⟩,
  ⟨19638,16289,1,[(0,8),(1,4),(2,4)],[0,0,2,2,0,0,1,3,1]⟩,
  ⟨19638,9728,1,[(1,4),(2,4)],[0,0,2,2,0,0,1,4,0]⟩,
  ⟨19638,16046,1,[(0,5),(0,5),(0,8),(1,4),(2,4)],[0,0,2,2,0,0,2,2,1]⟩,
  ⟨19638,9485,1,[(0,5),(0,5),(1,4),(2,4)],[0,0,2,2,0,0,2,3,0]⟩,
  ⟨19638,8756,1,[(0,5),(0,5),(0,6),(0,6),(1,4),(2,4)],[0,0,2,2,0,0,3,2,0]⟩,
  ⟨19557,16451,0,[(0,8),(1,4),(2,4)],[0,0,2,2,0,1,0,3,1]⟩]
private theorem rowPacket3_ok : rowPacket3.all RowReceipt.check=true := by decide

def rowPacket4 : List RowReceipt := [
  ⟨19557,9890,0,[(1,4),(2,4)],[0,0,2,2,0,1,0,4,0]⟩,
  ⟨19314,10133,0,[(0,5),(0,5),(1,4),(2,4)],[0,0,2,2,0,2,0,3,0]⟩,
  ⟨19557,19286,0,[(0,7),(0,8),(1,4),(2,6)],[0,0,2,2,1,0,0,1,3]⟩,
  ⟨19557,18557,0,[(0,8),(1,4),(2,7)],[0,0,2,2,1,0,0,2,2]⟩,
  ⟨19557,16370,0,[(1,4),(2,8)],[0,0,2,2,1,0,0,3,1]⟩,
  ⟨19314,18800,0,[(0,5),(0,7),(0,8),(1,4),(2,5)],[0,0,2,2,1,1,0,1,2]⟩,
  ⟨19314,16613,0,[(0,5),(0,8),(1,4),(2,5)],[0,0,2,2,1,1,0,2,1]⟩,
  ⟨18585,17342,0,[(0,5),(0,6),(0,6),(0,8),(1,4),(2,5)],[0,0,2,2,1,2,0,1,1]⟩]
private theorem rowPacket4_ok : rowPacket4.all RowReceipt.check=true := by decide

def rowPacket5 : List RowReceipt := [
  ⟨19314,19286,0,[(0,5),(0,7),(0,8),(1,4),(2,6)],[0,0,2,2,2,0,0,0,3]⟩,
  ⟨19314,18557,0,[(0,5),(0,8),(1,4),(2,7)],[0,0,2,2,2,0,0,1,2]⟩,
  ⟨18585,19286,0,[(0,5),(0,6),(0,7),(0,8),(1,4),(2,6)],[0,0,2,2,2,1,0,0,2]⟩,
  ⟨19557,16046,1,[(0,8),(1,5),(2,5)],[0,0,2,3,0,0,1,2,1]⟩,
  ⟨19557,9485,1,[(1,5),(2,5)],[0,0,2,3,0,0,1,3,0]⟩,
  ⟨19314,9971,0,[(1,5),(2,5)],[0,0,2,3,0,1,0,3,0]⟩,
  ⟨19314,18476,0,[(0,8),(1,5),(2,7)],[0,0,2,3,1,0,0,1,2]⟩,
  ⟨19314,16289,0,[(1,5),(2,8)],[0,0,2,3,1,0,0,2,1]⟩]
private theorem rowPacket5_ok : rowPacket5.all RowReceipt.check=true := by decide

def rowPacket6 : List RowReceipt := [
  ⟨18585,17018,0,[(0,6),(0,8),(1,5),(2,6)],[0,0,2,3,1,1,0,1,1]⟩,
  ⟨18585,18476,0,[(0,6),(0,8),(1,5),(2,7)],[0,0,2,3,2,0,0,0,2]⟩,
  ⟨18585,16289,0,[(0,6),(1,5),(2,8)],[0,0,2,3,2,0,0,1,1]⟩,
  ⟨18585,16046,0,[(1,6),(2,8)],[0,0,2,4,1,0,0,1,1]⟩,
  ⟨19548,6776,0,[(1,8),(2,4)],[0,0,3,0,1,1,3,1,0]⟩,
  ⟨19548,13256,0,[(1,8),(2,8)],[0,0,3,0,2,0,3,0,1]⟩,
  ⟨18576,16064,0,[(1,6),(2,8)],[0,0,3,3,1,0,0,1,1]⟩]
private theorem rowPacket6_ok : rowPacket6.all RowReceipt.check=true := by decide

def excludedRows : List RowReceipt := rowPacket0 ++ rowPacket1 ++ rowPacket2 ++ rowPacket3 ++ rowPacket4 ++ rowPacket5 ++ rowPacket6
private theorem allRowsOK : excludedRows.all RowReceipt.check=true := by
  simp only [excludedRows,List.all_append,rowPacket0_ok,rowPacket1_ok,rowPacket2_ok,rowPacket3_ok,rowPacket4_ok,rowPacket5_ok,rowPacket6_ok];rfl

def excludedCodes := excludedRows.map RowReceipt.key
theorem paid_excludedCodes (l : List Nat) (h : l∈excludedCodes) : CodePaid l := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
  exact c.valid (List.all_eq_true.mp allRowsOK c hc)

def liveCodes := orbitCodes.filter (fun l=>!excludedCodes.contains l)
theorem exact_nine_of_remaining
    (single : ∀ X Y : Owner, X≠Y → (∃ i,(packet X i).card=1) → Paid (X,Y))
    (live : ∀ l∈liveCodes, CodePaid l) : IsLeast (allCounts A G) 3 := by
  apply exact_nine_of_numeric_catalogue single
  intro l hl; by_cases h : l∈excludedCodes
  · exact paid_excludedCodes l h
  · exact live l (List.mem_filter.mpr ⟨hl,by simpa using h⟩)

end AllocationTheory.Incidence
