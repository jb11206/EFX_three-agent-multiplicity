import MinimumMultiplicity.PartitionGeometry.ThreeCycle
import MinimumMultiplicity.AllocationTheory.TranspositionComplete
import MinimumMultiplicity.AllocationTheory.ChartQuote
import MinimumMultiplicity.ExteriorGeometry.ActualMarks
namespace InventoryTheorem.Partition
open Finset ValuationTools.FiniteRepricing AllocationTheory AllocationTheory.AllInventory
abbrev A := Agent
variable {n:Nat}
local notation "Goods" => Fin (n+3)
local notation "Board" => A→Finset Goods
local notation "Market" => A→Goods→ℝ
private theorem complementary_rows : ∀ a : A, a≠0 → a=1 ∨ a=2 := by decide
theorem quote_partition_exits {v:Market} {b:A→ℝ} {X Y:Board}
  (q:QuotePair v b X Y) (ne:X≠Y) (t:Equiv.Perm A)
  (fmatch:∀i,X i=Y (t i)) (wide:∀i,2≤(X i).card):False:=by
  by_cases h:∃i,t i=i
  swap
  · have mov:∀i,t.symm i≠i:=by
      intro i e
      exact h ⟨i,(by simpa using (congrArg t e).symm)⟩
    exact InventoryTheorem.Cycle.exhaustive_cycle_impossible q.pos q.gen
      ⟨q.fullX,q.fairX,q.fullY,q.fairY,ne,q.exclusive⟩ t.symm mov
      (fun j=> by simpa using (fmatch (t.symm j)).symm) wide
  obtain ⟨fix,fixed⟩:=h
  let r : Equiv.Perm A := Equiv.swap 0 fix
  have r0 : r 0=fix := Equiv.swap_apply_left ..
  let w : Market := AllInventory.rowPrice r v
  let XX : Board := reorder X r
  let YY : Board := reorder Y r
  let j : A → ℝ := b ∘ r
  have context : QuotePair w j XX YY := q.labelling r
  let s : Equiv.Perm A := (r.trans t).trans r.symm
  have s0 : s 0=0 := by
    change r.symm (t (r 0))=0
    rw [r0,fixed,←r0,r.symm_apply_apply]
  have step (a : A) : XX a=YY (s a) := by
    change X (r a)=Y (r (r.symm (t (r a))))
    rw [r.apply_symm_apply]
    exact fmatch (r a)
  have ex (a : A) (a0 : a≠0) : s a≠0 :=
    fun h => a0 (s.injective (h.trans s0.symm))
  have s1 : s 1=2 := by
    rcases complementary_rows _ (ex 1 (by decide)) with one | two
    · have tt : s 2=2 :=
        (complementary_rows _ (ex 2 (by decide))).resolve_left
          (fun h => (by decide : (2:A)≠1) (s.injective (h.trans one.symm)))
      have eq : XX=YY := by
        funext a
        fin_cases a
        · change XX 0=YY 0; simpa only [s0] using step 0
        · change XX 1=YY 1; simpa only [one] using step 1
        · change XX 2=YY 2; simpa only [tt] using step 2
      apply False.elim
      apply ne
      funext a
      have g := congrFun eq (r.symm a)
      simpa only [XX,YY,reorder,r.apply_symm_apply] using g
    · exact two
  have s2 : s 2=1 :=
    (complementary_rows _ (ex 2 (by decide))).resolve_right
      (fun h => (by decide : (2:A)≠1) (s.injective (h.trans s1.symm)))
  let S := XX 0
  let P := XX 1
  let Q := XX 2
  have first : (![S,P,Q] : Board)=XX := by
    funext a
    fin_cases a <;> rfl
  have second : (![S,Q,P] : Board)=YY := by
    funext a
    fin_cases a
    · change XX 0=YY 0; simpa only [s0] using step 0
    · change XX 2=YY 1; simpa only [s2] using step 2
    · change XX 1=YY 2; simpa only [s1] using step 1
  have cut : FloorTrim.Cut univ S P Q :=
    full_named_cut XX context.fullX 0 1 2 (by decide) (by decide) (by decide)
  have entry : ∃ Z : Board, Full Z ∧ EFX w Z ∧ FloorAlternate w 0 Z (j 0) := by
    rcases context.matched 0 with x | y
    · exact ⟨XX,context.fullX,context.fairX,x⟩
    · exact ⟨YY,context.fullY,context.fairY,y⟩
  have sWide : 1<S.card := lt_of_lt_of_le (by decide : 1<2) (wide (r 0))
  have pWide : 1<P.card := lt_of_lt_of_le (by decide : 1<2) (wide (r 1))
  have qWide : 1<Q.card := lt_of_lt_of_le (by decide : 1<2) (wide (r 2))
  obtain ⟨Z,zf,ze,zx,zy⟩ := AllocationTheory.Transposition.third_from_matched_nonbare w
    context.pos context.gen S P Q cut sWide pWide qWide (by rw [first]; exact context.fairX)
    (by rw [second]; exact context.fairY) (context.max 0) entry
  rcases context.exclusive Z zf ze with h | h
  · exact zx (h.trans first.symm)
  · exact zy (h.trans second.symm)

end InventoryTheorem.Partition
