import MinimumMultiplicity.ValuationTools.HouseCone
namespace ValuationTools.TwoHouse
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
theorem leafSmall2 (w : W) (stock : Stock w)
    (width : ∀ i, w.r i = 0)
    (g0 : 0 ≤ w.v 0 + w.r 0 - w.b 0)
    (g1 : 0 ≤ w.v 0 + w.r 0 - w.c 0)
    (g2 : 0 ≤ w.c 1 - w.b 1)
    (g3 : 0 ≤ w.c 2 - w.b 2)
    (g7 : 0 ≤ w.v 2 + w.r 2 - w.b 2 - w.u 2)
    : ThreePlans w := by
  refine ⟨p12000,p12100,p01022,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨2, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · intro i k ne
    fin_cases i <;> fin_cases k
    · norm_num [p12000,pays,drop]
      linarith only [stock.r0h6]
    · norm_num [p12000,pays,drop]
      linarith only [stock.r0h6]
    · exact (ne rfl).elim
    · exact (ne rfl).elim
    · exact (ne rfl).elim
    · exact (ne rfl).elim
    · norm_num [p12000,pays,drop]
      linarith only [stock.r1h0]
    · norm_num [p12000,pays,drop]
      linarith only [stock.r1h6]
    · norm_num [p12000,pays,drop]
      linarith only [stock.r1h7]
    · norm_num [p12000,pays,drop]
      linarith only [stock.r1h8]
    · norm_num [p12000,pays,drop]
      linarith only [stock.r2h1]
    · exact (ne rfl).elim
    · norm_num [p12000,pays,drop]
      linarith only [stock.r2h6]
    · norm_num [p12000,pays,drop]
      linarith only [stock.r2h7]
    · norm_num [p12000,pays,drop]
      linarith only [stock.r2h8]
  · intro i k ne
    fin_cases i <;> fin_cases k
    · norm_num [p12100,pays,drop]
      linarith only [stock.r0h4, stock.r0h8]
    · norm_num [p12100,pays,drop]
      linarith only [stock.r0h4, stock.r0h6, stock.r0h8]
    · norm_num [p12100,pays,drop]
      linarith only [g0]
    · exact (ne rfl).elim
    · exact (ne rfl).elim
    · exact (ne rfl).elim
    · norm_num [p12100,pays,drop]
      linarith only [stock.r1h0, stock.r1h2]
    · exact (ne rfl).elim
    · norm_num [p12100,pays,drop]
      linarith only [stock.r1h0, stock.r1h2, (le_of_eq (show 0 = 0 - w.r 1 by simp [width]))]
    · norm_num [p12100,pays,drop]
      linarith only [stock.r1h2, stock.r1h5, stock.r1h6]
    · norm_num [p12100,pays,drop]
      linarith only [stock.r2h4, stock.r2h7]
    · exact (ne rfl).elim
    · norm_num [p12100,pays,drop]
      linarith only [g3]
    · norm_num [p12100,pays,drop]
      linarith only [stock.r2h1, (le_of_eq (show 0 = 0 - w.r 2 by simp [width]))]
    · norm_num [p12100,pays,drop]
      linarith only [stock.r2h5, stock.r2h6]
  · intro i k ne
    fin_cases i <;> fin_cases k
    · exact (ne rfl).elim
    · norm_num [p01022,pays,drop]
      linarith only [stock.r0h0, stock.r0h2]
    · exact (ne rfl).elim
    · norm_num [p01022,pays,drop]
      linarith only [stock.r0h0, stock.r0h2, (le_of_eq (show 0 = 0 - w.r 0 by simp [width]))]
    · norm_num [p01022,pays,drop]
      linarith only [stock.r0h0, stock.r0h2, stock.r0h9, (le_of_eq (show 0 = 0 - w.r 0 by simp [width]))]
    · norm_num [p01022,pays,drop]
      linarith only [stock.r1h4, stock.r1h7, g2]
    · exact (ne rfl).elim
    · norm_num [p01022,pays,drop]
      linarith only [g2]
    · norm_num [p01022,pays,drop]
      linarith only [stock.r1h1, (le_of_eq (show 0 = 0 - w.r 1 by simp [width]))]
    · norm_num [p01022,pays,drop]
      linarith only [stock.r1h5, stock.r1h6, g2]
    · norm_num [p01022,pays,drop]
      linarith only [stock.r2h0, g7]
    · norm_num [p01022,pays,drop]
      linarith only [stock.r2h3, stock.r2h4]
    · norm_num [p01022,pays,drop]
      linarith only [stock.r2h2, g7]
    · exact (ne rfl).elim
    · exact (ne rfl).elim
end ValuationTools.TwoHouse
