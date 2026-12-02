import MinimumMultiplicity.AllocationTheory.FixedReceiptLaw
import MinimumMultiplicity.AllocationTheory.ThreeMaps
namespace AllocationTheory.AllInventory
open ValuationTools.FiniteRepricing Finset
variable {k : Nat}
local notation "Goods" => Fin (k+3)
local notation "Pay" => (Agent → Goods → ℝ)
def PhysicalAccept (v : Pay) (i : Agent) (X : Goods → Agent) (j : Agent) : Prop :=
  ∀ q g, g∈packet X q → payment v i ((packet X q).erase g) ≤ payment v i (packet X j)
def Rigid (v : Pay) (i : Agent) (X : Goods → Agent) := ∀ j, PhysicalAccept v i X j → j=i

theorem three_of_rigid_pair (v : Pay) (nn : Nonnegative v) (i : Agent) (X Y : Goods → Agent)
    (fx : Fair v X) (fy : Fair v Y) (different : packet X i ≠ packet Y i)
    (rx : Rigid v i X) (ry : Rigid v i Y) : 3 ≤ count v := by
  classical
  by_contra no
  have xy : X≠Y := fun eq => different (eq ▸ rfl)
  have cover (Z : Goods → Agent) (fz : Fair v Z) : Z=X ∨ Z=Y := by
    by_contra! ne
    exact no (three_count_of_three xy (Ne.symm ne.1) (Ne.symm ne.2) fx fy fz)
  rcases physical_alternate_or_fixed_pair v nn i with ⟨Z,j,fz,neq,_,a⟩|⟨Z,W,zw,fz,fw,pair⟩
  · rcases cover Z fz with rfl|rfl
    · exact neq (rx _ a)
    · exact neq (ry _ a)
  · rcases cover Z fz with rfl|rfl <;> rcases cover W fw with x|y
    · exact zw x.symm
    · exact different (y ▸ pair)
    · exact different (x ▸ pair.symm)
    · exact zw y.symm

theorem rigid_of_dominant_head (v : Pay) (i : Agent) (X : Goods → Agent) (a : Goods)
    (ma : a∈packet X i)
    (bills : ∀ j, j≠i → payment v i (packet X j)<payment v i ((packet X i).erase a)) :
    Rigid v i X := by
  intro j accept
  by_contra ne
  exact (not_lt_of_ge (accept i a ma)) (bills j ne)

end AllocationTheory.AllInventory
