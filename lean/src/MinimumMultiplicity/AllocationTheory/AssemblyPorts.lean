import MinimumMultiplicity.AllocationTheory.ExactTwoBridge
import MinimumMultiplicity.AllocationTheory.TwoChoice
namespace AllocationTheory.Assembly
open Finset ValuationTools.FiniteRepricing Incidence

abbrev width (X : Owner) (i : A) := (packet X i).card
def key {v : Market} (p : Pair v) := canonical (vec (cells p.X p.Y))

theorem width_sum (X : Owner) : ∑ i:A,width X i=9 := by
  simpa [width,packet] using
    (Finset.sum_card_fiberwise_eq_card_filter (Finset.univ:Finset G) (Finset.univ:Finset A) X)

theorem width_at_most_five {X : Owner} (lo : ∀ i,2≤width X i) (i:A) : width X i≤5 := by
  have t:=width_sum X;rw [Fin.sum_univ_three] at t
  have a:=lo 0;have b:=lo 1;have c:=lo 2
  fin_cases i
  · change width X 0≤5;omega
  · change width X 1≤5;omega
  · change width X 2≤5;omega

def Bare {v} (p:Pair v) := ∃ i,width p.X i=1 ∨ width p.Y i=1
def Five {v} (p:Pair v) := ∃ i,width p.X i=5 ∨ width p.Y i=5
def AllTriple (X : Owner) := ∀ i,width X i=3

theorem Pair.needed {v} (p:Pair v) (x : ∀ i,2≤width p.X i) (y : ∀ i,2≤width p.Y i) :
    key p∈beyondTwoCodes := by
  have o : key p∈orbitCodes := List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_,nonbare_vec_mem p.ne x y,rfl⟩)
  have no : ¬CodePaid (key p) := fun h =>
    (not_le_of_gt p.small) (paid_of_canonical h v p.positive p.generic p.oldX p.oldY)
  have ne : key p∉excludedCodes := fun mem=>no (paid_excludedCodes _ mem)
  have live : key p∈liveCodes := List.mem_filter.mpr ⟨o,by simpa using ne⟩
  have np : key p∉pureKeys := fun mem=>no (paid_pureCodes _ mem)
  have adapt : key p∈adaptiveCodes := List.mem_filter.mpr ⟨live,by simpa using np⟩
  have nd : key p∉settledDuoKeys := fun mem=>no (paid_settledDuo _ mem)
  exact List.mem_filter.mpr ⟨adapt,by simpa using nd⟩

structure Nonbare {v:Market} (p : Pair v) : Prop where
  x : ∀ i,2≤width p.X i
  y : ∀ i,2≤width p.Y i
  needed : key p∈beyondTwoCodes
structure Narrow {v:Market} (p : Pair v) : Prop extends Nonbare p where
  xmax : ∀ i,width p.X i≤4
  ymax : ∀ i,width p.Y i≤4

def Permutes {v} (p:Pair v) (r : Equiv.Perm A) := ∀ i,packet p.X i=packet p.Y (r i)
def Same {v} (p:Pair v) := ∃ r, Permutes p r
def NoCommon {v} (p:Pair v) := ∀ i j,packet p.X i≠packet p.Y j
def Rotates {v} (p:Pair v) (n:Nat) := ∃ i j,i≠j ∧ packet p.X i=packet p.Y j ∧ width p.X i=n
def Stationary {v} (p:Pair v) (n:Nat) := ∃ i,packet p.X i=packet p.Y i ∧ width p.X i=n

inductive Sector where
  | singleton | anyFive | sameTransposition | sameCycle | noCommon
  | rotatingTwo | rotatingThree | rotatingFour
  | stationaryTwo | stationaryFour | stationaryThree333 | stationaryThreeMixed | stationaryThree432
  deriving DecidableEq,Repr

def Case {v} (s : Sector) (p : Pair v) : Prop :=
  match s with
  | .singleton => Bare p
  | .anyFive => Nonbare p ∧ Five p
  | .sameTransposition => Narrow p ∧ ∃ r,Permutes p r ∧ ∃ i,r i=i
  | .sameCycle => Narrow p ∧ ∃ r,Permutes p r ∧ ∀ i,r i≠i
  | .noCommon => Narrow p ∧ NoCommon p
  | .rotatingTwo => Narrow p ∧ ¬Same p ∧ Rotates p 2
  | .rotatingThree => Narrow p ∧ ¬Same p ∧ Rotates p 3
  | .rotatingFour => Narrow p ∧ ¬Same p ∧ Rotates p 4
  | .stationaryTwo => Narrow p ∧ ¬Same p ∧ Stationary p 2
  | .stationaryFour => Narrow p ∧ ¬Same p ∧ Stationary p 4
  | .stationaryThree333 => Narrow p ∧ ¬Same p ∧ Stationary p 3 ∧ AllTriple p.X ∧ AllTriple p.Y
  | .stationaryThreeMixed => Narrow p ∧ ¬Same p ∧ Stationary p 3 ∧
       ((AllTriple p.X∧¬AllTriple p.Y)∨(¬AllTriple p.X∧AllTriple p.Y))
  | .stationaryThree432 => Narrow p ∧ ¬Same p ∧ Stationary p 3 ∧ ¬AllTriple p.X ∧ ¬AllTriple p.Y

def Port (s : Sector) (B : Nat) := ∀ (v : Market),StrongPricing.Bounded B v → ∀ p : Pair v, Case s p → False

private theorem positive_width {X:Owner} (sur : Function.Surjective X) (i : A) : 0<width X i := by
  obtain ⟨g,gg⟩:=sur i
  exact Finset.card_pos.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,gg⟩⟩

theorem case_exhaustive {v} (p : Pair v) : ∃ s, Case s p := by
  classical
  by_cases b : Bare p
  · exact ⟨.singleton,b⟩
  have x (i:A) : 2≤width p.X i := by
    have := positive_width p.surjX i
    have ne : width p.X i≠1 := fun k=>b ⟨i,Or.inl k⟩
    omega
  have y (i:A) : 2≤width p.Y i := by
    have := positive_width p.surjY i
    have ne : width p.Y i≠1 := fun k=>b ⟨i,Or.inr k⟩
    omega
  have nb : Nonbare p := ⟨x,y,p.needed x y⟩
  by_cases five : Five p
  · exact ⟨.anyFive,nb,five⟩
  have hw (i:A) : width p.X i≤4 ∧ width p.Y i≤4 := by
    have a:=width_at_most_five x i;have b:=width_at_most_five y i
    have u : width p.X i≠5 := fun k=>five ⟨i,Or.inl k⟩
    have w : width p.Y i≠5 := fun k=>five ⟨i,Or.inr k⟩
    omega
  have narrow : Narrow p := ⟨nb,fun i=>(hw i).1,fun i=>(hw i).2⟩
  by_cases same : Same p
  · obtain ⟨r,rr⟩:=same
    by_cases f : ∃ i,r i=i
    · exact ⟨.sameTransposition,narrow,r,rr,f⟩
    · exact ⟨.sameCycle,narrow,r,rr,fun i h=>f ⟨i,h⟩⟩
  by_cases none : NoCommon p
  · exact ⟨.noCommon,narrow,none⟩
  simp only [NoCommon,not_forall,Decidable.not_not] at none
  obtain ⟨i,j,bank⟩:=none
  have w : width p.X i=2 ∨ width p.X i=3 ∨ width p.X i=4 := by have := x i;have := (hw i).1;omega
  by_cases stay : i=j
  · subst j
    rcases w with t|t|t
    · exact ⟨.stationaryTwo,narrow,same,⟨i,bank,t⟩⟩
    · have h : Stationary p 3 := ⟨i,bank,t⟩
      by_cases a : AllTriple p.X <;> by_cases b : AllTriple p.Y
      · exact ⟨.stationaryThree333,narrow,same,h,a,b⟩
      · exact ⟨.stationaryThreeMixed,narrow,same,h,Or.inl ⟨a,b⟩⟩
      · exact ⟨.stationaryThreeMixed,narrow,same,h,Or.inr ⟨a,b⟩⟩
      · exact ⟨.stationaryThree432,narrow,same,h,a,b⟩
    · exact ⟨.stationaryFour,narrow,same,⟨i,bank,t⟩⟩
  · rcases w with t|t|t
    · exact ⟨.rotatingTwo,narrow,same,⟨i,j,stay,bank,t⟩⟩
    · exact ⟨.rotatingThree,narrow,same,⟨i,j,stay,bank,t⟩⟩
    · exact ⟨.rotatingFour,narrow,same,⟨i,j,stay,bank,t⟩⟩

theorem exact_of_ports (B : Nat) (ports : ∀ s,Port s B) : IsLeast (allCounts A G) 3 := by
  apply exact_of_no_pair B
  intro v strong p
  obtain ⟨s,h⟩:=case_exhaustive p
  exact ports s v strong p h

theorem exact_of_separate_ports (B : Nat) (bound : Sector→Nat)
    (common : ∀ s,bound s≤B) (ports : ∀ s,Port s (bound s)) : IsLeast (allCounts A G) 3 := by
  apply exact_of_ports B
  exact fun s v b p h=>ports s v (StrongPricing.bounded_mono (common s) b) p h

end AllocationTheory.Assembly
