import MinimumMultiplicity.InventoryTheorem.Exact

/-! # Minimum EFX multiplicity for three agents

At every finite inventory of at least four goods, the least achievable number
of complete labelled EFX allocations under nonnegative additive real valuations
is exactly three. The literal specification quantifies over every good owned
by the rival, including goods of zero value to the observer. -/
namespace MinimumMultiplicity

/-- The sharp minimum count for any finite type of individually labelled goods. -/
theorem exact_three (G : Type) [Fintype G] [DecidableEq G] (large : 4 ≤ Fintype.card G) :
    IsLeast (ValuationTools.FiniteRepricing.allCounts (Fin 3) G) 3 :=
  InventoryTheorem.Dispatch.unrestricted_minimum G large

/-- The same result for the separately stated definition using physical owner maps. -/
theorem literal_answer : LiteralEFX.Answer :=
  InventoryTheorem.Dispatch.answers_original_literal_question

#print axioms exact_three
#print axioms literal_answer
end MinimumMultiplicity
