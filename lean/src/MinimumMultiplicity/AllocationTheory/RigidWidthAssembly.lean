import MinimumMultiplicity.AllocationTheory.RigidWidthBudget

namespace AllocationTheory.AllInventory

open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

noncomputable abbrev leafRotation : Equiv.Perm Agent :=
  Equiv.ofBijective ![2,0,1] (by decide)

theorem kept_atom_paid_by_other_head (w : G → ℝ) (nn : ∀ g, 0 ≤ w g)
    (F : Finset G) (f : G) (ff : f ∈ F) (more : (F.erase f).Nonempty)
    {h : ℝ} (best : MaxPhysicalHead w F h) :
    w f ≤ h := by
  obtain ⟨x,xx⟩ := more
  have fx : f ≠ x := (mem_erase.mp xx).1.symm
  have sub : ({f} : Finset G) ⊆ F.erase x :=
    singleton_subset_iff.mpr (mem_erase.mpr ⟨fx,ff⟩)
  have bound := val_mono w nn sub
  simp only [val, sum_singleton] at bound
  exact bound.trans (best.2 x (mem_erase.mp xx).2)

theorem actual_swap_forces_marked_pair_fee (w : G → ℝ) (nn : ∀ g, 0 ≤ w g)
    (F Q : Finset G) (fd : Disjoint F Q) (f q : G) (ff : f ∈ F) (qq : q ∈ Q)
    (nF : (F.erase f).Nonempty) (nQ : (Q.erase q).Nonempty)
    (fh : MaxPhysicalHead w F (val w (F.erase f)))
    (Qpaid : val w (F.erase f) ≤ val w Q)
    (first : val w Q < val w (insert q (F.erase f)))
    (bad : ∃ g ∈ insert f (Q.erase q),
      val w (insert q (F.erase f)) < val w ((insert f (Q.erase q)).erase g)) :
    3 ≤ Q.card ∧ ∃ d ∈ Q.erase q, w q + w d < w f := by
  have fn : f ∉ Q.erase q := fun hf => disjoint_left.mp fd ff (mem_erase.mp hf).2
  obtain ⟨g,gg,fail⟩ := bad
  have nof : g ≠ f := by
    intro eq
    subst g
    rw [erase_insert fn] at fail
    exact (not_lt_of_ge ((val_erase_le w nn q Q qq).trans first.le)) fail
  have eg := (mem_insert.mp gg).resolve_left nof
  have sub : f ∉ (Q.erase q).erase g := fun t => fn (mem_erase.mp t).2
  have qDelEq := val_erase w q Q qq
  have actual := (erase_insert_of_ne (Ne.symm nof) : (insert f (Q.erase q)).erase g =
       insert f ((Q.erase q).erase g))
  rw [actual,val_insert w f _ sub] at fail
  have selected : val w Q < w f + val w ((Q.erase q).erase g) :=
    first.trans fail
  have width : 3 ≤ Q.card := by
    by_contra! h
    have eq1 : (Q.erase q).card=1 := by
      have dec := card_erase_add_one (s:=Q) qq
      have pn := card_pos.mpr nQ
      omega
    obtain ⟨z,zs⟩ := card_eq_one.mp eq1
    have gz : g=z := by rwa [zs,mem_singleton] at eg
    subst g
    rw [zs] at selected
    simp only [erase_singleton, val_empty, add_zero] at selected
    exact (not_lt_of_ge ((kept_atom_paid_by_other_head w nn F f ff nF fh).trans Qpaid))
      selected
  obtain ⟨h,m⟩ := max_physical_head_exists w (Q.erase q) nQ
  obtain ⟨d,hd,eq⟩ := m.1
  have compare : w f + val w ((Q.erase q).erase g) ≤ w f + h := by linarith [m.2 g eg]
  have over := selected.trans_le compare
  have eh := val_erase w d (Q.erase q) hd
  refine ⟨width,d,hd,?_⟩
  linarith

theorem crossed_rigid_width_four (v : Price) (hp : Positive v)
    {bB bA : ℝ} (mB : MaximalPotential v bB)
    (mA : MaximalPotential (rowPrice leafRotation v) bA)
    (K Q F : Finset G) (Y : Bills)
    (old : ExhaustivePair v (![K,Q,F] : Bills) Y) (miss : ∀ i, Y i ≠ K)
    (floor : bB ≤ val (v 0) K) (rigid : RigidOn v 1 ![K,Q,F])
    (alt : Accepts v 2 ![K,Q,F] 1) (q f p : G)
    (qQ : q ∈ Q) (fF : f ∈ F) (pK : p ∈ K)
    (nF : (F.erase f).Nonempty) (nQ : (Q.erase q).Nonempty)
    (qmax : MaxPhysicalHead (v 1) Q (val (v 1) (Q.erase q)))
    (fmax : MaxPhysicalHead (v 2) F (val (v 2) (F.erase f)))
    (leaf : bA = val (v 2) Q)
    (margin : val (v 2) Q - val (v 2) (F.erase f) < v 2 q)
    (cheap : val (v 2) K ≤ val (v 2) (F.erase f))
    (fee : val (v 1) (Q.erase q) < val (v 1) (K.erase p) + v 1 q) :
    4 ≤ Q.card := by
  have nn := fun g => (hp 2 g).le
  have fq := full_disjoint ![K,Q,F] old.fullX (i:=2) (j:=1) (by decide)
  have qn : q ∉ F.erase f := fun t => disjoint_left.mp fq (mem_erase.mp t).2 qQ
  have form := val_insert (v 2) q _ qn
  have high : val (v 2) Q < val (v 2) (insert q (F.erase f)) := by linarith
  have whole : val (v 2) (F.erase f) ≤ val (v 2) Q := alt 2 f fF
  have dominates : ∀ g ∈ K,
      val (v 2) (K.erase g) ≤ val (v 2) (insert q (F.erase f)) := by
    intro g hg
    exact (val_erase_le _ nn _ _ hg).trans
      (cheap.trans (val_mono _ nn (subset_insert _ _)))
  have failed := rigid_swap_forces_leaf_rival_failure v hp mB K Q F Y old miss
    floor rigid alt q f qQ fF nF nQ qmax dominates
  obtain ⟨width,d,dd,aFee⟩ := actual_swap_forces_marked_pair_fee (v 2) nn F Q fq
    f q fF qQ nF nQ fmax whole high failed
  have c1 := rigid_crossed_c_budget v hp mB K Q F Y old miss floor rigid alt
    q f qQ fF nF nQ qmax
  have cm := min_atom_of_max_head (v 1) Q q qQ qmax d (mem_erase.mp dd).2
  have cf := rigid_max_head_above_others v hp ![K,Q,F] 1 rigid qmax 2 (by decide)
  have cAtom : v 1 f ≤ val (v 1) (Q.erase q) := by
    have mini : ({f} : Finset G) ⊆ F := singleton_subset_iff.mpr fF
    have w := val_mono (v 1) (fun g => (hp 1 g).le) mini
    simp only [val, sum_singleton] at w
    exact w.trans cf.le
  have aOne : bA < val (v 2) (F.erase f) + v 2 q := by linarith
  exact shadow_rigid_width_four (rowPrice leafRotation v) (fun i => hp (leafRotation i))
    mA F K Q (rotated_kqf_full K Q F old.fullX) f p q d fF pK qQ
    (mem_erase.mp dd).2 (mem_erase.mp dd).1.symm width leaf aOne aFee c1 fee cm cAtom

end AllocationTheory.AllInventory
