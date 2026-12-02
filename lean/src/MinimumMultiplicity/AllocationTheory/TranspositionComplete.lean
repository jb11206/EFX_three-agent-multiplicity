import MinimumMultiplicity.AllocationTheory.TranspositionFinish
import MinimumMultiplicity.AllocationTheory.TranspositionQuotes

namespace AllocationTheory.Transposition
open Finset AllocationTheory.AllInventory
open AllocationTheory.CrossingScalar (Cross)
open AllocationTheory.FloorTrim (Cut)
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

private def move : Equiv.Perm Agent := Equiv.swap 1 2

private theorem move_board (S P Q : Finset G) :
    reorder (![S,P,Q] : Bills) move=![S,Q,P] := by
  funext i; fin_cases i <;> rfl

private theorem move_twice (i : Agent) : move (move i)=i := by
  fin_cases i <;> rfl

private theorem move_accept (v : Price) (S P Q : Finset G) (i j : Agent) :
    Accepts v i ![S,Q,P] (move j) ↔ Accepts v i ![S,P,Q] j := by
  rw [←move_board]
  simpa only [move_twice] using
    (accepts_reorder v i (![S,P,Q] : Bills) move (move j))

private theorem Family.swapExteriors {v : Price} {S P Q : Finset G} (f : Family v S P Q) :
    Family v S Q P := by
  have c : Cut univ S Q P := by
    refine ⟨f.cut.fe,f.cut.fd,f.cut.de.symm,?_⟩
    rw [union_right_comm,f.cut.full]
  exact ⟨c,f.sN,f.qN,f.pN,f.second,f.first,fun T tf te => (f.cover T tf te).symm⟩

private theorem Family.repriceMovers {v : Price} {S P Q : Finset G} (f : Family v S P Q) :
    Family (rowPrice move v) S P Q := by
  have forwards (X : Bills) (h : EFX v X) :
      EFX (rowPrice move v) (reorder X move) := by
    intro i j g hg
    exact h (move i) (move j) g hg
  have one : EFX (rowPrice move v) (![S,P,Q] : Bills) := by
    simpa only [move_board] using forwards (![S,Q,P] : Bills) f.second
  have two : EFX (rowPrice move v) (![S,Q,P] : Bills) := by
    simpa only [move_board] using forwards (![S,P,Q] : Bills) f.first
  refine ⟨f.cut,f.sN,f.pN,f.qN,one,two,?_⟩
  intro Z zf ze
  let W := reorder Z move.symm
  have back : reorder W move=Z := by
    funext j
    change Z (move.symm (move j))=Z j
    rw [move.symm_apply_apply]
  rcases f.cover W (full_reorder Z zf move.symm) (fair_back v move ze) with e|e
  · right; rw [←back,e,move_board]
  · left; rw [←back,e,move_board]

private theorem Family.crossing_against_offerQ {v : Price} {S P Q : Finset G} (f : Family v S P Q)
    (p : Positive v) (gen : ∀ i, DistinctRow (v i))
    (wideS : 1<S.card) (wideP : 1<P.card) (wideQ : 1<Q.card)
    (offer : Accepts v 0 ![S,P,Q] 2)
    (u : G) (up : IsLeastAtom (v 1) P u) :
    let H := val (v 1) (P.erase u)
    (¬ Accepts v 0 ![S,P,Q] 1) ∧
    (∀ g∈Q, val (v 1) (Q.erase g)≤H) ∧
    (∀ g∈S, val (v 1) (S.erase g)≤H) ∧
    H+H<val (v 1) (S∪P) ∧
    ∃ D E, Cross S P D E ∧ H<val (v 1) D ∧ H<val (v 1) E := by
  dsimp only
  let H := val (v 1) (P.erase u)
  let z := min (val (v 2) P) (val (v 2) Q)
  have m2 : RowPotential v 2 z := f.mover_quotes p gen (Or.inr offer) 2 (by decide)
  obtain ⟨r1,r2⟩ := f.movers_refuse_spectator (Or.inr offer)
  have b0 : val (v 2) S≤z := price_spectator_le_min p 2
    f.movers_cross_accept.2 (f.first 2) r2
  obtain ⟨a,aq⟩ := leastAtom_exists (v 1) Q f.qN
  have lead : H<val (v 1) (Q.erase a) → False := by
    intro rev
    have ro : ¬ Accepts v 1 ![S,Q,P] 0 :=
      fun t => r1 ((move_accept v S P Q 1 0).mp t)
    have wrong : ¬ Accepts v 0 ![S,Q,P] 1 :=
      f.swapExteriors.rejects_dominant_exterior p wideS wideQ ro
        m2 b0 (min_le_left _ _) a aq (fun g gp => (up.head_le g gp).trans rev.le)
    exact wrong ((move_accept v S P Q 0 2).mpr offer)
  have heads : ∀ g∈Q, val (v 1) (Q.erase g)≤H :=
    fun g gq => (aq.head_le g gq).trans (le_of_not_gt lead)
  have noP := f.rejects_dominant_exterior p wideS wideP r1
    m2 b0 (min_le_right _ _) u up heads
  have start := f.leading_crossing_start p wideS wideP r1
    m2 b0 (min_le_right _ _) u up heads
  exact ⟨noP,heads,start⟩

private theorem Family.with_offerQ_absurd {v : Price} {S P Q : Finset G} (f : Family v S P Q)
    (p : Positive v) (gen : ∀ i, DistinctRow (v i))
    (wideS : 1<S.card) (wideP : 1<P.card) (wideQ : 1<Q.card)
    {b : ℝ} (quote : RowPotential v 0 b) (bmax : b≤max (val (v 0) P) (val (v 0) Q))
    (offer : Accepts v 0 ![S,P,Q] 2) : False := by
  obtain ⟨a,ap⟩ := leastAtom_exists (v 1) P f.pN
  obtain ⟨b2,bp⟩ := leastAtom_exists (v 2) P f.pN
  obtain ⟨noP,hQ,hS,_,D,E,dc,dh,eh⟩ :=
    f.crossing_against_offerQ p gen wideS wideP wideQ offer a ap
  let v' := rowPrice move v
  have pp : Positive v' := fun i g => p (move i) g
  have gg : ∀ i, DistinctRow (v' i) := fun i => gen (move i)
  have ob : Accepts v' 0 ![S,P,Q] 2 := offer
  have bb : IsLeastAtom (v' 1) P b2 := bp
  obtain ⟨_,q2,_,mass,_⟩ :=
    f.repriceMovers.crossing_against_offerQ pp gg wideS wideP wideQ ob b2 bb
  have better : val (v 0) P<val (v 0) Q := by
    by_contra! worse
    apply noP
    intro j g gj
    exact (offer j g gj).trans worse
  have bq : b≤val (v 0) Q := by simpa only [max_eq_right better.le] using bmax
  exact f.stable_exterior_finishes p quote bq D E dc
    (val (v 1) (P.erase a)) (val (v 2) (P.erase b2))
    dh eh hS ap.head_le hQ q2 mass.le

theorem Family.no_matched_spectator {v : Price} {S P Q : Finset G} (f : Family v S P Q)
    (p : Positive v) (gen : ∀ i, DistinctRow (v i))
    (wideS : 1<S.card) (wideP : 1<P.card) (wideQ : 1<Q.card)
    {b : ℝ} (quote : RowPotential v 0 b)
    (entry : ∃ X : Bills, Full X ∧ EFX v X ∧ FloorAlternate v 0 X b) :
    False := by
  obtain ⟨alt,_,bmax⟩ := f.spectator_offer entry
  rcases alt with one|two
  · exact f.swapExteriors.with_offerQ_absurd p gen wideS wideQ wideP quote
      (by simpa only [max_comm] using bmax) ((move_accept v S P Q 0 1).mpr one)
  · exact f.with_offerQ_absurd p gen wideS wideP wideQ quote bmax two

theorem third_from_matched_nonbare (v : Price) (p : Positive v)
    (gen : ∀ i, DistinctRow (v i))
    (S P Q : Finset G) (cut : Cut univ S P Q)
    (wideS : 1<S.card) (wideP : 1<P.card) (wideQ : 1<Q.card)
    (first : EFX v ![S,P,Q]) (second : EFX v ![S,Q,P])
    {b : ℝ} (quote : RowPotential v 0 b)
    (entry : ∃ X : Bills, Full X ∧ EFX v X ∧ FloorAlternate v 0 X b) :
    ∃ Z : Bills, Full Z ∧ EFX v Z ∧ Z≠![S,P,Q] ∧ Z≠![S,Q,P] := by
  classical
  by_contra no
  have cover : ∀ Z : Bills, Full Z → EFX v Z → Z=![S,P,Q] ∨ Z=![S,Q,P] := by
    intro Z zf ze
    by_contra! ne
    exact no ⟨Z,zf,ze,ne.1,ne.2⟩
  have ne (T : Finset G) (w : 1<T.card) : T.Nonempty :=
    card_pos.mp (Nat.zero_lt_one.trans w)
  let f : Family v S P Q :=
    ⟨cut,ne S wideS,ne P wideP,ne Q wideQ,first,second,cover⟩
  exact f.no_matched_spectator p gen wideS wideP wideQ quote entry

end AllocationTheory.Transposition
