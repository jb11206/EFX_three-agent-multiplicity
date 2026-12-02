import MinimumMultiplicity.AllocationTheory.CertifiedTwo
namespace AllocationTheory.AllInventory
open ValuationTools.FiniteRepricing Finset
variable {k : Nat}
local notation "Gg" => Fin (k+3)
local notation "P" => (Agent → Gg → ℝ)
local notation "B" => (Agent → Finset Gg)
def PairAt (v : P) (i : Agent) : Prop :=
  ∃ X Y, Full X ∧ EFX v X ∧ Full Y ∧ EFX v Y ∧ X i=Y i ∧ X≠Y

theorem pair_back (v : P) (p : Equiv.Perm Agent) (i : Agent) (pair : PairAt (rowPrice p v) i) :
    PairAt v (p i) := by
  obtain ⟨X,Y,fx,ex,fy,ey,same,ne⟩ := pair
  refine ⟨reorder X p.symm,reorder Y p.symm,full_reorder X fx _,fair_back v p ex,
    full_reorder Y fy _,fair_back v p ey,by simpa [reorder] using same,?_⟩
  intro eq;apply ne;funext a
  simpa only [reorder,Equiv.symm_apply_apply] using congrFun eq (p a)

theorem alternate_or_pair_positive (v : P) (hp : Positive v) (gen : ∀ i, DistinctRow (v i))
    (i : Agent) : Alternate v i ∨ PairAt v i := by
  classical
  let p := Equiv.swap 0 i
  let w := rowPrice p v
  have norm : Alternate w 0 ∨ PairAt w 0 := by
    by_cases uq : UniqueAt w 0
    · exact Or.inl (alternate_under_unique_at w (fun a b => hp (p a) b) (gen _) uq)
    · right
      simp only [UniqueAt,not_forall] at uq
      obtain ⟨X,Y,fx,ex,fy,ey,same,ne⟩ := uq
      exact ⟨X,Y,fx,ex,fy,ey,same,ne⟩
  have pi : p 0=i := Equiv.swap_apply_left ..
  rcases norm with a|b
  · left;exact pi ▸ alternate_back v p 0 a
  · right;exact pi ▸ pair_back v p 0 b

theorem accepts_preserved {v w : P} (ps : Preserves v w) {i : Agent} {X : B} {j : Agent}
    (acc : Accepts w i X j) : Accepts v i X j := by
  intro q g mg;by_contra neg
  exact (not_lt_of_ge (acc q g mg)) (ps i _ _ (lt_of_not_ge neg))

theorem efx_preserved {v w : P} (ps : Preserves v w) {X : B} (ef : EFX w X) : EFX v X :=
  fun i => accepts_preserved ps (ef i)

theorem alternate_or_fixed_pair (v : P) (nn : Nonnegative v) (i : Agent) : Alternate v i ∨ PairAt v i := by
  obtain ⟨w,p,g,ps⟩ := pricing v nn
  rcases alternate_or_pair_positive w p g i with ⟨X,fx,ex,j,ne,a⟩|⟨X,Y,fx,ex,fy,ey,same,ne⟩
  · exact Or.inl ⟨X,fx,efx_preserved ps ex,j,ne,accepts_preserved ps a⟩
  · exact Or.inr ⟨X,Y,fx,efx_preserved ps ex,fy,efx_preserved ps ey,same,ne⟩

theorem physical_alternate_or_fixed_pair (v : P) (nn : Nonnegative v) (i : Agent) :
    (∃ (X : Gg → Agent) (j : Agent), Fair v X ∧ j≠i ∧ packet X j ≠ packet X i ∧
      ∀ q g, g∈packet X q → payment v i ((packet X q).erase g) ≤ payment v i (packet X j)) ∨
    ∃ X Y : Gg → Agent, X ≠ Y ∧ Fair v X ∧ Fair v Y ∧ packet X i = packet Y i := by
  obtain ⟨w,p,g,ps⟩ := pricing v nn
  rcases alternate_or_pair_positive w p g i with ⟨X,fx,ex,j,ne,a⟩|⟨X,Y,fx,ex,fy,ey,same,ne⟩
  · left
    refine ⟨physicalOwner X fx,j,physical_fair v X fx (efx_preserved ps ex),ne,?_,?_⟩
    · rw [physical_packet,physical_packet];exact (receipt_injective w p X fx ex).ne ne
    · intro q t mem;rw [physical_packet] at mem;rw [physical_packet,physical_packet]
      exact accepts_preserved ps a q t mem
  · right
    refine ⟨physicalOwner X fx,physicalOwner Y fy,?_,physical_fair v X fx (efx_preserved ps ex),
      physical_fair v Y fy (efx_preserved ps ey),by simpa only [physical_packet] using same⟩
    intro eq;apply ne;funext j
    rw [←physical_packet X fx j,←physical_packet Y fy j]
    exact congrArg (fun W => packet W j) eq

end AllocationTheory.AllInventory
