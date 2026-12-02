import MinimumMultiplicity.AllocationTheory.TerminalStock
namespace AllocationTheory.AllInventory
open ValuationTools.FiniteRepricing Finset
variable {k : Nat}
local notation "Gg" => Fin (k+3)
local notation "Pay" => (Agent → Gg → ℝ)
local notation "Bundles" => (Agent → Finset Gg)

def FloorAlternate (v : Pay) (i : Agent) (Y : Bundles) (b : ℝ) :=
  ∃ j, j≠i ∧ Accepts v i Y j ∧ b≤val (v i) (Y i) ∧ b≤val (v i) (Y j)
theorem matched_at_potential (v : Pay) (X : Bundles) (hX : Admissible v X)
    (hm : MatchingPattern (fun i j => Accepts v i X j)) :
    ∃ Y, Full Y ∧ EFX v Y ∧ FloorAlternate v 0 Y (potential v X) := by
  have mk (p : Equiv.Perm Agent) (act : ∀ i,Accepts v i X (p i)) (special : p 0=0 ∨ p 0=1) :
      ∃ Y, Full Y ∧ EFX v Y ∧ FloorAlternate v 0 Y (potential v X) := by
    let Y := reorder X p
    have li : potential v X≤val (v 0) (X 0) := min_le_left _ _
    have ri : potential v X≤val (v 0) (X 1) := min_le_right _ _
    have target (u : Agent) (ne : u≠p 0) (a : Accepts v 0 X u)
        (bill : potential v X≤val (v 0) (X u)) (own : potential v X≤val (v 0) (X (p 0))) :
        FloorAlternate v 0 Y (potential v X) := by
      refine ⟨p.symm u,?_,(accepts_reorder v 0 X p _).mpr (by simpa using a),own,?_⟩
      · intro eq;exact ne (by simpa using congrArg p eq)
      · simpa [Y,reorder] using bill
    refine ⟨Y,full_reorder X hX.1 p,fair_reordered v X p act,?_⟩
    rcases special with a|b
    · exact target 1 (by rw[a];decide) hX.2.2.1 ri (by rw [a];exact li)
    · exact target 0 (by rw[b];decide) hX.2.1 li (by rw [b];exact ri)
  rcases hm with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · exact mk (Equiv.ofBijective ![0,1,2] (by decide)) (by intro i;fin_cases i <;> assumption) (Or.inl rfl)
  · exact mk (Equiv.ofBijective ![0,2,1] (by decide)) (by intro i;fin_cases i <;> assumption) (Or.inl rfl)
  · exact mk (Equiv.ofBijective ![1,0,2] (by decide)) (by intro i;fin_cases i <;> assumption) (Or.inr rfl)
  · exact mk (Equiv.ofBijective ![1,2,0] (by decide)) (by intro i;fin_cases i <;> assumption) (Or.inr rfl)

def MaximalPotential (v : Pay) (b : ℝ) := ∃ X, Admissible v X ∧ b=potential v X ∧
    ∀ Y, Admissible v Y → potential v Y≤b

theorem maximal_priced_dichotomy (v : Pay) (hp : Positive v) (gen : DistinctRow (v 0)) :
    ∃ b, MaximalPotential v b ∧
      ((∃ Y, Full Y ∧ EFX v Y ∧ FloorAlternate v 0 Y b) ∨
       ∃ Q : Finset Gg, b<val (v 0) Q ∧ TwoWith v Q) := by
  obtain ⟨X,hX,_,xy,max⟩ := maximal_admissible_ordered v hp gen
  refine ⟨potential v X,⟨X,hX,rfl,max⟩,?_⟩
  by_cases hmat : MatchingPattern (fun i j => Accepts v i X j)
  · left;exact matched_at_potential v X hX hmat
  · right;obtain ⟨g,t,dg,dt⟩ := terminal_data v hp X hX xy max hmat
    exact ⟨X 1,by rw [potential,min_eq_left xy.le];exact xy,two_in_terminal_middle v hp X hX xy max dg dt⟩

theorem minimum_cut_le_maximal (v : Pay) (hp : Positive v) {b : ℝ} (max : MaximalPotential v b)
    (W : Bundles) (fw : Full W) : ∃ j, val (v 0) (W j)≤b := by
  by_contra! all
  obtain ⟨Y,ad,inc⟩ := rebalance_above v hp W fw b all
  obtain ⟨_,_,_,upper⟩ := max
  exact (not_lt_of_ge (upper Y ad)) inc

theorem physical_eq_of_bills {X Y : Bundles} (fx : Full X) (fy : Full Y)
    (eq : physicalOwner X fx=physicalOwner Y fy) : X=Y := by
  funext i;rw [←physical_packet X fx i,←physical_packet Y fy i]
  exact congrArg (fun D => packet D i) eq

theorem three_of_potential_improvement (v : Pay) (hp : Positive v) (gen : DistinctRow (v 0))
    (X Y : Bundles) (fx : Full X) (ex : EFX v X) (fy : Full Y) (ey : EFX v Y)
    (different : X 0≠Y 0) (c : ℝ) (witness : ∀ b, MaximalPotential v b → c≤b)
    (lx : ¬FloorAlternate v 0 X c) (ly : ¬FloorAlternate v 0 Y c) : 3≤count v := by
  classical
  have xy : physicalOwner X fx≠physicalOwner Y fy := fun eq => different (congrFun (physical_eq_of_bills fx fy eq) 0)
  by_contra no
  have cover (Z : Bundles) (fz : Full Z) (ez : EFX v Z) : Z=X ∨ Z=Y := by
    by_contra! ne
    exact no (three_count_of_three xy
      (fun eq => ne.1 (physical_eq_of_bills fz fx eq.symm))
      (fun eq => ne.2 (physical_eq_of_bills fz fy eq.symm))
      (physical_fair v X fx ex) (physical_fair v Y fy ey) (physical_fair v Z fz ez))
  obtain ⟨b,max,⟨Z,fz,ez,j,ne,a,b1,b2⟩|⟨Q,_,W,U,fw,ew,fu,eu,wq,uq,wu⟩⟩ := maximal_priced_dichotomy v hp gen
  · have alt : FloorAlternate v 0 Z c := ⟨j,ne,a,(witness b max).trans b1,(witness b max).trans b2⟩
    exact (cover Z fz ez).elim (fun h => lx (h ▸ alt)) (fun h => ly (h ▸ alt))
  · rcases cover W fw ew with hw|hw <;> rcases cover U fu eu with hu|hu
    · exact wu (hw.trans hu.symm)
    · exact different (by rw [←hw,←hu,wq,uq])
    · exact different (by rw [←hu,←hw,wq,uq])
    · exact wu (hw.trans hu.symm)

end AllocationTheory.AllInventory
