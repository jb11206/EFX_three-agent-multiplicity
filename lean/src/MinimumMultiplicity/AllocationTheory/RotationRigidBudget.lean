import MinimumMultiplicity.AllocationTheory.RotationNoCross

namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

theorem named_full_total (w : G → ℝ) (X : Bills) (xf : Full X)
    (i j o : Agent) (ij : i≠j) (io : i≠o) (jo : j≠o) :
    val w (X i)+val w (X j)+val w (X o)=val w univ := by
  have cut := full_named_cut X xf i j o ij io jo
  have parts : Disjoint (X i∪X j) (X o) := disjoint_union_left.mpr ⟨cut.fe,cut.de⟩
  have main := sum_union (f:=w) parts
  rw [cut.full,sum_union cut.fd] at main
  exact main.symm

theorem rotating_rigid_holder_quote (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (i j o : Agent)
    (ij : i≠j) (io : i≠o) (jo : j≠o)
    (move : Y j=X i) (rigid : RigidOn v i X) :
    Qualified v b Y i j ∧ ¬Accepts v i Y o ∧ b i=min (val (v i) (Y i)) (val (v i) (Y j)) := by
  have nx := nonempty_receipts v c.pos X c.fullX c.fairX
  have ny := nonempty_receipts v c.pos Y c.fullY c.fairY
  obtain ⟨H,max⟩ := max_physical_head_exists (v i) (X i) (nx i)
  obtain ⟨g,gx,gh⟩ := max.1
  have p := rigid_max_head_above_others v c.pos X i rigid max j ij.symm
  have q := rigid_max_head_above_others v c.pos X i rigid max o io.symm
  have fresh : (X i).erase g≠Y i := by
    intro eq
    obtain ⟨t,tj⟩ := ny i
    have xi := mem_of_mem_erase (eq.symm ▸ tj)
    have bj : t∈Y j := move.symm ▸ xi
    exact disjoint_left.mp (full_disjoint Y c.fullY ij) tj bj
  have lb := fresh_own_head_below_row_potential v c.pos i X Y c.fullX c.fairX (c.max i)
    g gx fresh c.exclusive
  rw [gh] at lb
  have pay : H≤val (v i) (Y i) := by
    have gy : g∈Y j := move.symm ▸ gx
    have r := c.fairY i j g gy
    rwa [move,gh] at r
  have tx := named_full_total (v i) X c.fullX i j o ij io jo
  have ty := named_full_total (v i) Y c.fullY i j o ij io jo
  rw [move] at ty
  have less : val (v i) (Y o)<H := by linarith
  have noO : ¬Accepts v i Y o := by
    intro y
    have h := y j g (move.symm ▸ gx)
    rw [move,gh] at h
    linarith
  rcases c.matched i with ⟨l,ln,act,_,_⟩ | ⟨l,ln,act,own,alt⟩
  · exact False.elim (rigid l ln act)
  · have ne : l≠o := fun e => noO (e ▸ act)
    have out : l=j := only_third i o j l io ij jo.symm ln ne
    subst l
    have cap := row_potential_ge_acceptable_pair v i (c.max i) Y c.fullY c.fairY j ij.symm act
    exact ⟨⟨act,own,alt⟩,noO,le_antisymm (le_min own alt) cap⟩

end AllocationTheory.AllInventory
