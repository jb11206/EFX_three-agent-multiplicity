import MinimumMultiplicity.AllocationTheory.StableSeatAll

namespace AllocationTheory.AllInventory
open Finset
open ValuationTools.FiniteRepricing
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

theorem row_potential_ge_acceptable_pair (v : Price) (i : Agent) {b : ℝ}
    (q : RowPotential v i b) (X : Bills) (fx : Full X) (ex : EFX v X)
    (j : Agent) (ji : j≠i) (aj : Accepts v i X j) :
    min (val (v i) (X i)) (val (v i) (X j))≤b := by
  let r : Equiv.Perm Agent := Equiv.swap 0 i
  have ri : r 0=i := Equiv.swap_apply_left ..
  let w := rowPrice r v
  let Z := reorder X r
  let t : Agent := r.symm j
  have t0 : t≠0 := by
    intro h; apply ji
    have rj := congrArg r h
    simpa [t,ri] using rj
  let s : Equiv.Perm Agent := Equiv.swap 1 t
  have s0 : s 0=0 := by
    simp [s, Equiv.swap_apply_def, Ne.symm t0]
  have s1 : s 1=t := Equiv.swap_apply_left ..
  let Y := reorder Z s
  have zf : Full Z := full_reorder X fx r
  have yfull : Full Y := full_reorder Z zf s
  have fairZ : EFX w Z := by
    intro u z g mem
    exact ex (r u) (r z) g mem
  have ac0 : Accepts w 0 Y 0 := by
    apply (accepts_reorder w 0 Z s 0).mpr
    rw [s0]
    exact fairZ 0
  have ac1 : Accepts w 0 Y 1 := by
    apply (accepts_reorder w 0 Z s 1).mpr
    rw [s1]
    change Accepts v (r 0) (reorder X r) t
    apply (accepts_reorder v (r 0) X r t).mpr
    simpa [t,ri] using aj
  have s2 : s 2≠0 := fun h => (by decide : (2:Agent)≠0) (s.injective (h.trans s0.symm))
  have at2 : Accepts w (s 2) Y 2 := (accepts_reorder w (s 2) Z s 2).mpr (fairZ (s 2))
  have obs : Accepts w 1 Y 2 ∨ Accepts w 2 Y 2 := by
    generalize eq : s 2=z at at2 s2
    fin_cases z
    · exact False.elim (s2 rfl)
    · exact Or.inl at2
    · exact Or.inr at2
  have yy : Admissible w Y := ⟨yfull,ac0,ac1,obs⟩
  have max : MaximalPotential w b := q
  obtain ⟨_,_,_,up⟩ := max
  have proof := up Y yy
  simpa [potential,Y,Z,reorder,rowPrice,w,s0,s1,t,ri] using proof

theorem row_maximum_has_alternate_of_no_pair (v : Price) (p : Positive v)
    (gen : ∀ i, DistinctRow (v i)) (i : Agent) (no : ¬ PairAt v i) :
    ∃ b : ℝ, RowPotential v i b ∧ ∃ X : Bills, Full X ∧ EFX v X ∧ FloorAlternate v i X b := by
  let r : Equiv.Perm Agent := Equiv.swap 0 i
  have ri : r 0=i := Equiv.swap_apply_left ..
  let w := rowPrice r v
  obtain ⟨b,max,alt | pair⟩ := maximal_priced_dichotomy w (fun j g => p (r j) g) (gen (r 0))
  · obtain ⟨Z,zf,ze,j,j0,acc,a,e⟩ := alt
    let X := reorder Z r.symm
    have Xfull := full_reorder Z zf r.symm
    have Xfair := fair_back v r ze
    have jn : r j≠i := fun eq => j0 (r.injective (eq.trans ri.symm))
    have oldAc : Accepts v i X (r j) := by
      apply (accepts_reorder v i Z r.symm (r j)).mpr
      have aci : Accepts v i Z j := by
        intro u g h
        have zv := acc u g h
        change val (v (r 0)) ((Z u).erase g)≤val (v (r 0)) (Z j) at zv
        simpa only [ri] using zv
      simpa only [Equiv.symm_apply_apply] using aci
    have own : b≤val (v i) (X i) := by
      have inv : r.symm i=0 := by rw [←ri, Equiv.symm_apply_apply]
      simpa [X,reorder,w,rowPrice,ri,inv] using a
    have altB : b≤val (v i) (X (r j)) := by
      simpa [X,reorder,w,rowPrice,ri] using e
    exact ⟨b,max,X,Xfull,Xfair,r j,jn,oldAc,own,altB⟩
  · obtain ⟨K,_,X,Y,fx,xe,fy,ye,xk,yk,xy⟩ := pair
    have bad : PairAt w 0 := ⟨X,Y,fx,xe,fy,ye,xk.trans yk.symm,xy⟩
    exact False.elim (no (ri ▸ pair_back v r 0 bad))

end AllocationTheory.AllInventory
