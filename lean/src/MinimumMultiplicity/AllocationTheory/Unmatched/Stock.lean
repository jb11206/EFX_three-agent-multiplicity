import MinimumMultiplicity.AllocationTheory.FreshSeat
import MinimumMultiplicity.AllocationTheory.TerminalStock
import MinimumMultiplicity.AllocationTheory.PairTerminal

namespace AllocationTheory.AllInventory.Unmatched

open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Pay" => Agent → G → ℝ
local notation "B" => Agent → Finset G

theorem two_high_excluded (v : Pay) (pos : Positive v) {b : ℝ} (M : MaximalPotential v b)
    (U W T : Finset G) (f : Full (![U,W,T] : B)) (i : Agent) (oi : i≠0)
    (acc : Accepts v i ![U,W,T] 2) : ¬(b<val (v 0) U ∧ b<val (v 0) W) := by
  have ext : i=1 ∨ i=2 := by fin_cases i <;> first | exact False.elim (oi rfl) | decide
  rintro ⟨hu,hw⟩
  rcases strict_potential_cap v pos M U W T f i ext acc with a|a
  · exact (not_le_of_gt hu) a
  · exact (not_le_of_gt hw) a

structure Stock (v : Pay) (X : B) : Prop where
  adm : Admissible v X
  ordered : val (v 0) (X 0)<val (v 0) (X 1)
  maximal : ∀ Y, Admissible v Y → potential v Y ≤ potential v X
  fail : ¬MatchingPattern (fun i j => Accepts v i X j)

theorem Stock.floor {v : Pay} {X : B} (s : Stock v X) :
    MaximalPotential v (val (v 0) (X 0)) := by
  have eq : potential v X=val (v 0) (X 0) := min_eq_left s.ordered.le
  exact ⟨X,s.adm,eq.symm,fun Y a => (s.maximal Y a).trans_eq eq⟩

theorem Stock.middle {v : Pay} {X : B} (s : Stock v X) (pos : Positive v) :
    TwoWith v (X 1) := by
  obtain ⟨g,t,dg,dt⟩ := terminal_data v pos X s.adm s.ordered s.maximal s.fail
  exact two_in_terminal_middle v pos X s.adm s.ordered s.maximal dg dt

theorem Stock.mixed {v : Pay} {X : B} (s : Stock v X) (pos : Positive v)
    {i : Agent} (hi : i≠0) {g : G} (d : TerminalData v X i g) :
    ∃ p∈X 0, val (v i) ((X 2).erase g) < val (v i) (insert g ((X 0).erase p)) := by
  classical
  have gP : g∉X 0 := fun h => (by decide : (0:Agent)≠2) (full_owner_unique X s.adm.1 h d.mem)
  let Y : B := ![insert g (X 0), X 1, (X 2).erase g]
  have fy : Full Y := by
    have m := movePacket_partition univ X s.adm.1 0 2 (by decide) g d.mem
    have eq : movePacket X 0 2 g = Y := by funext a; fin_cases a <;> rfl
    rwa [eq] at m
  have cap := two_high_excluded v pos s.floor (insert g (X 0)) (X 1) ((X 2).erase g) fy i hi
  have no : ¬Accepts v i Y 2 := by
    intro a
    apply cap a
    refine ⟨?_,s.ordered⟩
    rw [val_insert _ _ _ gP]; linarith [pos 0 g]
  by_contra! deny
  apply no
  intro j x mem
  fin_cases j
  · change x∈insert g (X 0) at mem
    change val (v i) ((insert g (X 0)).erase x) ≤ val (v i) ((X 2).erase g)
    rcases mem_insert.mp mem with rfl | old
    · simpa [gP] using d.overP.le
    · have ne : x≠g := fun h => gP (h ▸ old)
      rw [erase_insert_of_ne ne.symm]
      exact deny x old
  · exact (val_erase_le (v i) (fun x => (pos i x).le) _ _ mem).trans d.overQ.le
  · exact val_erase_le (v i) (fun x => (pos i x).le) _ _ mem

theorem Stock.two_lower {v : Pay} {X : B} (s : Stock v X) (pos : Positive v) :
    2≤(X 0).card := by
  obtain ⟨g,t,d,e⟩ := terminal_data v pos X s.adm s.ordered s.maximal s.fail
  obtain ⟨p,hp,ineq⟩ := s.mixed pos (i:=1) (by decide) d
  by_contra! h
  have eq : X 0={p} := eq_singleton_iff_unique_mem.mpr ⟨hp,by
    intro a ma
    by_contra ne
    have sub : ({a,p}:Finset G) ⊆ X 0 := by simpa [insert_subset_iff] using And.intro ma hp
    have cc := card_le_card sub
    simp [ne] at cc
    omega⟩
  have posraw : 0< val (v 1) ((X 2).erase g) :=
    (val_nonneg _ (fun x => (pos 1 x).le) _).trans_lt d.overP
  obtain ⟨a,ma⟩ : ((X 2).erase g).Nonempty := by
    by_contra! empty
    rw [empty,val_empty] at posraw
    exact (lt_irrefl _ posraw)
  have bound : v 1 g ≤ val (v 1) ((X 2).erase g) := by
    have h1 := d.least a (mem_of_mem_erase ma)
    have h2 := val_mono (v 1) (fun x => (pos 1 x).le) (singleton_subset_iff.mpr ma)
    simpa [val] using h1.trans (by simpa [val] using h2)
  simpa [eq,val] using (not_lt_of_ge bound) (by simpa [eq,val] using ineq)

end AllocationTheory.AllInventory.Unmatched
