import MinimumMultiplicity.AllocationTheory.RigidCrossed

namespace AllocationTheory.AllInventory

open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

theorem fresh_physical_full_cut_impossible (v : Price) (hp : Positive v)
    {b : ℝ} (mx : MaximalPotential v b) {X Y : Bills} (old : ExhaustivePair v X Y)
    (K U V : Finset G) (xK : X 0 ≠ K) (yK : Y 0 ≠ K)
    (hi : b < val (v 0) K) (full : Full (![K,U,V] : Bills))
    (au : Accepts v 1 ![K,U,V] 1) (av : Accepts v 2 ![K,U,V] 2) : False := by
  have fair := strict_crossing_bank_lifts v hp mx K U V full hi au av
  rcases old.exhaust _ full fair with x | y
  · exact xK (congrFun x 0).symm
  · exact yK (congrFun y 0).symm

theorem fresh_raw_cut_forces_chooser_budget (v : Price) (hp : Positive v)
    {b : ℝ} (mx : MaximalPotential v b)
    {X Y : Bills} (old : ExhaustivePair v X Y) (F : Finset G)
    (noX : X 0 ≠ F) (noY : Y 0 ≠ F) (high : b < val (v 0) F)
    (D : Finset G) (ds : D ⊆ bankPool F)
    (dn : D.Nonempty) (dr : (bankPool F \ D).Nonempty)
    {c a : ℝ}
    (cHead : ∀ g ∈ F, val (v 1) (F.erase g) ≤ c)
    (aHead : ∀ g ∈ F, val (v 2) (F.erase g) ≤ a)
    (pD : c ≤ val (v 1) D) (pE : c ≤ val (v 1) (bankPool F \ D)) :
    val (v 2) (bankPool F) < 2*a := by
  by_contra! h
  have nC := fun g => (hp 1 g).le
  have nA := fun g => (hp 2 g).le
  obtain ⟨U,us,_,_,cu,cv,uv,vu⟩ :=
    TwoRow.divider_ticket (v 1) (v 2) nC nA (bankPool F) D ds dn dr c a pD pE
      (TwoRow.chooser_floor (v 2) nA _ _ (Or.inr h))
  let V := bankPool F \ U
  have dv : Disjoint U V := disjoint_left.mpr fun x xu xv => (mem_sdiff.mp xv).2 xu
  have ee : U ∪ V = bankPool F := union_sdiff_of_subset us
  have full : Full (![F,U,V] : Bills) := full_from_bank_pool dv ee
  have au : Accepts v 1 ![F,U,V] 1 := by
    intro i g hg;fin_cases i
    · exact (cHead g hg).trans cu
    · exact val_erase_le _ nC _ _ hg
    · exact uv g hg
  have av : Accepts v 2 ![F,U,V] 2 := by
    intro i g hg;fin_cases i
    · exact (aHead g hg).trans cv
    · exact vu g hg
    · exact val_erase_le _ nA _ _ hg
  exact fresh_physical_full_cut_impossible v hp mx old F U V noX noY high full au av

theorem min_atom_of_max_head (w : G → ℝ) (P : Finset G)
    (q : G) (qp : q ∈ P) (h : MaxPhysicalHead w P (val w (P.erase q))) :
    ∀ x ∈ P, w q ≤ w x := by
  intro x xp
  have qv := val_erase w q P qp
  have xv := val_erase w x P xp
  have best := h.2 x xp
  linarith

theorem erase_substitute_total (w : G → ℝ) (P : Finset G) (q f : G)
    (qp : q ∈ P) (fo : f ∉ P) :
    val w (insert f (P.erase q)) = val w P - w q + w f := by
  have qv := val_erase w q P qp
  have nv : f ∉ P.erase q := fun h => fo (mem_erase.mp h).2
  rw [val_insert w f _ nv]
  linarith

theorem added_head_bound (w : G → ℝ) (P : Finset G) (q : G) (qP : q ∉ P)
    {a : ℝ} (m : MaxPhysicalHead w P a)
    (g : G) (hg : g ∈ insert q P) :
    val w ((insert q P).erase g) ≤ max (val w P) (a + w q) := by
  by_cases gq : g=q
  · subst g
    rw [erase_insert qP]
    exact le_max_left _ _
  · have gp := (mem_insert.mp hg).resolve_left gq
    have nq : q ∉ P.erase g := fun t => qP (mem_erase.mp t).2
    rw [erase_insert_of_ne (Ne.symm gq),val_insert w q _ nq]
    exact (by have a' := m.2 g gp; linarith : w q + val w (P.erase g) ≤ a + w q).trans
      (le_max_right _ _)

theorem crossed_rigid_fee_from_donation (v : Price) (hp : Positive v)
    {b : ℝ} (mx : MaximalPotential v b)
    (F P Q : Finset G) (Y : Bills)
    (old : ExhaustivePair v (![F,P,Q] : Bills) Y) (miss : ∀ i, Y i ≠ F)
    (floor : b ≤ val (v 0) F) (cheap : val (v 0) P < b)
    (rigid : RigidOn v 2 ![F,P,Q]) (q : G) (qQ : q ∈ Q)
    (qmax : MaxPhysicalHead (v 2) Q (val (v 2) (Q.erase q))) {a : ℝ}
    (pmax : MaxPhysicalHead (v 2) P a) :
    val (v 2) (Q.erase q) < a + v 2 q := by
  obtain ⟨g,gg,veto⟩ :=
    rigid_leaf_forces_donation_fee v hp mx F P Q Y old miss floor cheap rigid q qQ qmax
  have dp := full_disjoint ![F,P,Q] old.fullX (i:=1) (j:=2) (by decide)
  have no : q ∉ P := fun t => disjoint_left.mp dp t qQ
  have h := veto.trans_le (added_head_bound (v 2) P q no pmax g gg)
  have pay := rigid_max_head_above_others v hp ![F,P,Q] 2 rigid qmax 1 (by decide)
  change val (v 2) P < val (v 2) (Q.erase q) at pay
  rcases le_total (val (v 2) P) (a + v 2 q) with le | le
  · rwa [max_eq_right le] at h
  · rw [max_eq_left le] at h
    exact False.elim ((not_lt_of_ge pay.le) h)

end AllocationTheory.AllInventory
