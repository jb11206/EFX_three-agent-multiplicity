import MinimumMultiplicity.AllocationTheory.ChartStationaryOrigins

namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

def DifferentPartitions (X Y : Bills) : Prop := ∀ p : Equiv.Perm Agent, reorder X p≠Y

theorem DifferentPartitions.flip {X Y : Bills} (h : DifferentPartitions X Y) :
    DifferentPartitions Y X := by
  intro p e
  apply h p.symm
  funext a
  have he := congrFun e (p.symm a)
  simpa only [reorder,p.apply_symm_apply] using he.symm

theorem DifferentPartitions.labelling {X Y : Bills} (h : DifferentPartitions X Y)
    (r : Equiv.Perm Agent) : DifferentPartitions (reorder X r) (reorder Y r) := by
  intro p e
  apply h (r.symm.trans (p.trans r))
  funext a
  have he := congrFun e (r.symm a)
  change X (r (p (r.symm a))) = Y a
  simpa only [reorder,r.apply_symm_apply] using he

theorem QuotePair.exhaustive {v : Price} {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (ne : X≠Y) : ExhaustivePair v X Y :=
  ⟨c.fullX,c.fairX,c.fullY,c.fairY,ne,c.exclusive⟩

private theorem index_third_exists : ∀ i j : Agent, i≠j → ∃ q, i≠q ∧ j≠q := by decide

private theorem not_self_old_head_eq {v : Price} {X : Bills} (i j : Agent) (ij : i≠j)
    (pos : Positive v) (xf : Full X) (xe : EFX v X) (g : G) : (X i).erase g≠X j := by
  intro h
  obtain ⟨t,tj⟩ := nonempty_receipts v pos X xf xe j
  have ti := mem_of_mem_erase (h.symm ▸ tj)
  exact disjoint_left.mp (full_disjoint X xf ij) ti tj

theorem rotating_accepts_at_exact_floor (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (i j : Agent) (ij : i≠j)
    (moves : Y i=X j) (ef : val (v i) (X j)=b i) : Accepts v i X j := by
  intro r g gr
  rw [ef]
  by_cases ri : r=i
  · subst r
    have ne : (X i).erase g≠Y i := fun e => not_self_old_head_eq i j ij c.pos c.fullX c.fairX g (e.trans moves)
    exact fresh_own_head_below_row_potential v c.pos i X Y c.fullX c.fairX (c.max i) g gr ne c.exclusive
  · have ne : i≠r := fun e => ri e.symm
    obtain ⟨o,io,ro⟩ := index_third_exists i r ne
    exact foreign_head_below_row_potential v c.pos i r o ne io ro X c.fullX c.fairX (c.max i) g gr

private theorem stock_relabel_neq {v : Price} {X : Bills} (p : Positive v) (f : Full X)
    (e : EFX v X) (r : Equiv.Perm Agent) (i : Agent) (no : r i≠i) :
    reorder X r≠X :=
  fun eq => no (receipt_injective v p X f e (congrFun eq i))

theorem flexible_rotating_holder_implies_rigid (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (no : DifferentPartitions X Y)
    (moves : Y 1=X 0) (flex : ∃ t, t≠0 ∧ Accepts v 0 X t) :
    RigidOn v 2 X := by
  have init : ExhaustivePair v X Y := c.exhaustive (by
    intro eq
    apply no (Equiv.refl _)
    funext a
    exact congrFun eq a)
  have p02 := different_partition_reciprocal c.pos init no 0 2 (by decide)
  have cyc := different_partition_three_flexible c.pos init no
  obtain ⟨a,an,pay⟩ := flex
  have aph : Accepts v 0 X 1 ∨ Accepts v 0 X 2 := by
    fin_cases a
    · exact False.elim (an rfl)
    · exact Or.inl pay
    · exact Or.inr pay
  intro t t2 ct
  have cph : Accepts v 2 X 0 ∨ Accepts v 2 X 1 := by
    fin_cases t
    · exact Or.inl ct
    · exact Or.inr ct
    · exact False.elim (t2 rfl)
  have all3 (B : ∃ j, j≠1 ∧ Accepts v 1 X j) : False := by
    apply cyc
    intro i
    fin_cases i
    · exact ⟨a,an,pay⟩
    · exact B
    · exact ⟨t,t2,ct⟩
  rcases lt_trichotomy (val (v 1) (X 0)) (b 1) with high | eq | low
  · rcases c.matched 1 with ⟨j,jn,ac,_,bound⟩ | ⟨j,_,_,owner,_⟩
    · have nb : j≠0 := by
        intro e
        subst j
        exact (not_le_of_gt high) bound
      exact all3 ⟨j,jn,ac⟩
    · exact (not_le_of_gt high) (moves ▸ owner)
  · exact all3 ⟨0,by decide,rotating_accepts_at_exact_floor v c 1 0 (by decide) moves eq⟩
  · have noA1 : ¬Accepts v 0 X 1 := by
      intro A
      let r : Equiv.Perm Agent := Equiv.swap 0 1
      let W := reorder X r
      have Wf : Full W := full_reorder X c.fullX r
      have ne1 : W≠X := stock_relabel_neq c.pos c.fullX c.fairX r 1 (by decide)
      have ne2 : W≠Y := no r
      have other : ∀ a≠1, Accepts v a W a := by
        intro a ao
        fin_cases a
        · exact (accepts_reorder v 0 X r 0).mpr A
        · exact False.elim (ao rfl)
        · exact (accepts_reorder v 2 X r 2).mpr (c.fairX 2)
      exact no_strict_bank_other v c 1 W Wf ne1 ne2 low other
    have A2 := aph.resolve_left noA1
    rcases cph with C0 | C1
    · exact p02 A2 C0
    · let r : Equiv.Perm Agent := Equiv.ofBijective ![2,0,1] (by decide)
      let W := reorder X r
      have Wf : Full W := full_reorder X c.fullX r
      have ne1 : W≠X := stock_relabel_neq c.pos c.fullX c.fairX r 1 (by decide)
      have ne2 : W≠Y := no r
      have other : ∀ a≠1, Accepts v a W a := by
        intro a ao
        fin_cases a
        · exact (accepts_reorder v 0 X r 0).mpr A2
        · exact False.elim (ao rfl)
        · exact (accepts_reorder v 2 X r 2).mpr C1
      exact no_strict_bank_other v c 1 W Wf ne1 ne2 low other

theorem flexible_second_holder_implies_rigid (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (no : DifferentPartitions X Y)
    (moves : Y 1=X 0) (flex : ∃ t, t≠1 ∧ Accepts v 1 Y t) : RigidOn v 2 Y := by
  let r : Equiv.Perm Agent := Equiv.swap 0 1
  let w := rowPrice r v
  let P := reorder Y r
  let Q := reorder X r
  let budget := b ∘ r
  have ct : QuotePair w budget P Q := c.flip.labelling r
  have nd : DifferentPartitions P Q := no.flip.labelling r
  have fx : ∃ t, t≠0 ∧ Accepts w 0 P t := by
    obtain ⟨t,tn,ac⟩ := flex
    refine ⟨r.symm t,?_ ,?_⟩
    · intro h
      exact tn (by
        have eq := congrArg r h
        rw [r.apply_symm_apply] at eq
        exact eq)
    · change Accepts v 1 (reorder Y r) (r.symm t)
      exact (accepts_reorder v 1 Y r (r.symm t)).mpr (by simpa only [r.apply_symm_apply] using ac)
  have rigid := flexible_rotating_holder_implies_rigid w ct nd moves.symm fx
  intro t tn p
  apply rigid (r.symm t)
  · intro h
    apply tn
    have d := congrArg r h
    rw [r.apply_symm_apply] at d
    exact d
  · change Accepts v 2 (reorder Y r) (r.symm t)
    exact (accepts_reorder v 2 Y r _).mpr (by simpa only [r.apply_symm_apply] using p)

theorem not_both_rigid_in_quote_pair (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (i : Agent) (rx : RigidOn v i X) (ry : RigidOn v i Y) :
    False := by
  rcases c.matched i with ⟨j,jn,act,_,_⟩ | ⟨j,jn,act,_,_⟩
  · exact rx j jn act
  · exact ry j jn act

theorem rigid_via_own_head (v : Price) (X : Bills) (i : Agent) (g : G)
    (gh : g∈X i) (big : ∀ j≠i, val (v i) (X j)<val (v i) ((X i).erase g)) :
    RigidOn v i X := by
  intro j jn p
  exact (not_le_of_gt (big j jn)) (p i g gh)

theorem rigidity_transfer_subsets (v : Price) (pos : Positive v)
    (X Y : Bills) (i : Agent) (many : (X i).Nonempty) (rigid : RigidOn v i X)
    (more : X i⊆Y i)
    (less : ∀ j≠i, ∃ t, t≠i ∧ Y j⊆X t) : RigidOn v i Y := by
  obtain ⟨H,hh⟩ := max_physical_head_exists (v i) (X i) many
  obtain ⟨g,gx,hg⟩ := hh.1
  have old := rigid_max_head_above_others v pos X i rigid hh
  have monoCut : (X i).erase g⊆(Y i).erase g := by
    intro t ht
    exact mem_erase.mpr ⟨(mem_erase.mp ht).1,more (mem_erase.mp ht).2⟩
  apply rigid_via_own_head v Y i g (more gx)
  intro j jn
  obtain ⟨a,an,sub⟩ := less j jn
  exact lt_of_le_of_lt (val_mono (v i) (fun t=>(pos i t).le) sub)
    (lt_of_lt_of_le (old a an) (hg ▸ val_mono (v i) (fun t=>(pos i t).le) monoCut))

theorem flexible_when_rival_buys_own_heads (v : Price) (pos : Positive v)
    (X : Bills) (i j : Agent) (ji : j≠i) (own : (X i).Nonempty)
    (pay : ∀ g∈X i, val (v i) ((X i).erase g)≤val (v i) (X j)) :
    ∃ t, t≠i ∧ Accepts v i X t := by
  classical
  by_contra! no
  obtain ⟨H,hh⟩ := max_physical_head_exists (v i) (X i) own
  have h := rigid_max_head_above_others v pos X i no hh j ji
  obtain ⟨g,gG,e⟩ := hh.1
  exact (not_le_of_gt h) (e ▸ pay g gG)

private theorem subset_third_receipt (W : Bills) (full : Full W)
    (D : Finset G) (i j o : Agent)
    (ij : i≠j) (io : i≠o) (jo : j≠o)
    (di : Disjoint D (W i)) (dj : Disjoint D (W j)) : D⊆W o := by
  intro g gd
  obtain ⟨a,ga,_⟩ := full.2 g (mem_univ _)
  have ni : a≠i := fun e => disjoint_left.mp di gd (e ▸ ga)
  have nj : a≠j := fun e => disjoint_left.mp dj gd (e ▸ ga)
  exact (only_third i j o a ij io jo ni nj) ▸ ga

private theorem finite_other_one_two : ∀ j : Agent, j≠2 → j=0 ∨ j=1 := by decide

theorem rotating_noncrossing_impossible (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (no : DifferentPartitions X Y)
    (move : Y 1=X 0)
    (noncross : Disjoint (X 1) (Y 0) ∨ Disjoint (X 1) (Y 2) ∨
                Disjoint (X 2) (Y 0) ∨ Disjoint (X 2) (Y 2)) : False := by
  have subX (T : Finset G) (r : Agent) (hr : r≠0) (d0 : Disjoint T (X 0))
      (dt : Disjoint T (X r)) : T⊆X (if r=1 then 2 else 1) := by
    fin_cases r
    · exact False.elim (hr rfl)
    · exact subset_third_receipt X c.fullX T 0 1 2 (by decide) (by decide) (by decide) d0 dt
    · exact subset_third_receipt X c.fullX T 0 2 1 (by decide) (by decide) (by decide) d0 dt
  have subY (T : Finset G) (r : Agent) (hr : r≠1) (d1 : Disjoint T (Y 1))
      (dt : Disjoint T (Y r)) : T⊆Y (if r=0 then 2 else 0) := by
    fin_cases r
    · exact subset_third_receipt Y c.fullY T 1 0 2 (by decide) (by decide) (by decide) d1 dt
    · exact False.elim (hr rfl)
    · exact subset_third_receipt Y c.fullY T 1 2 0 (by decide) (by decide) (by decide) d1 dt
  have y0x0 : Disjoint (Y 0) (X 0) := by rw [←move]; exact full_disjoint Y c.fullY (by decide)
  have y2x0 : Disjoint (Y 2) (X 0) := by rw [←move]; exact full_disjoint Y c.fullY (by decide)
  have x1y1 : Disjoint (X 1) (Y 1) := by rw [move]; exact full_disjoint X c.fullX (by decide)
  have x2y1 : Disjoint (X 2) (Y 1) := by rw [move]; exact full_disjoint X c.fullX (by decide)
  have nx := nonempty_receipts v c.pos X c.fullX c.fairX
  have ny := nonempty_receipts v c.pos Y c.fullY c.fairY
  have leftFlex (a : Agent) (a0 : a≠0) (bound : Y 0⊆X a) :
      ∃ t, t≠0 ∧ Accepts v 0 X t := by
    apply flexible_when_rival_buys_own_heads v c.pos X 0 a a0 (nx 0)
    intro g hg
    have p := c.fairY 0 1 g (move.symm ▸ hg)
    exact (move ▸ p).trans (val_mono (v 0) (fun x=>(c.pos 0 x).le) bound)
  have rightFlex (a : Agent) (a1 : a≠1) (bound : X 1⊆Y a) :
      ∃ t, t≠1 ∧ Accepts v 1 Y t := by
    apply flexible_when_rival_buys_own_heads v c.pos Y 1 a a1 (ny 1)
    intro g hg
    have p := c.fairX 1 0 g (move ▸ hg)
    exact (move.symm ▸ p).trans (val_mono (v 1) (fun x=>(c.pos 1 x).le) bound)
  have casePR (h : Disjoint (X 1) (Y 0)) : False := by
    have l := leftFlex 2 (by decide) (subX _ 1 (by decide) y0x0 h.symm)
    have r := rightFlex 2 (by decide) (subY _ 0 (by decide) x1y1 h)
    exact not_both_rigid_in_quote_pair v c 2
      (flexible_rotating_holder_implies_rigid v c no move l)
      (flexible_second_holder_implies_rigid v c no move r)
  rcases noncross with h | h | h | h
  · exact casePR h
  · have pr : X 1⊆Y 0 := subY _ 2 (by decide) x1y1 h
    have sq : Y 2⊆X 2 := subX _ 1 (by decide) y2x0 h.symm
    have rY := flexible_second_holder_implies_rigid v c no move (rightFlex 0 (by decide) pr)
    have rX : RigidOn v 2 X := by
      apply rigidity_transfer_subsets v c.pos Y X 2 (ny 2) rY sq
      intro j jn
      rcases finite_other_one_two j jn with rfl | rfl
      · exact ⟨1,by decide,move.ge⟩
      · exact ⟨0,by decide,pr⟩
    exact not_both_rigid_in_quote_pair v c 2 rX rY
  · have rp : Y 0⊆X 1 := subX _ 2 (by decide) y0x0 h.symm
    have qs : X 2⊆Y 2 := subY _ 0 (by decide) x2y1 h
    have rX := flexible_rotating_holder_implies_rigid v c no move (leftFlex 1 (by decide) rp)
    have rY : RigidOn v 2 Y := by
      apply rigidity_transfer_subsets v c.pos X Y 2 (nx 2) rX qs
      intro j jn
      rcases finite_other_one_two j jn with rfl | rfl
      · exact ⟨1,by decide,rp⟩
      · exact ⟨0,by decide,move.le⟩
    exact not_both_rigid_in_quote_pair v c 2 rX rY
  · by_cases dis : Disjoint (X 1) (Y 0)
    · exact casePR dis
    · have both : (X 1∩Y 0).Nonempty := Finset.nonempty_iff_ne_empty.mpr
        (fun e => dis (Finset.disjoint_iff_inter_eq_empty.mpr e))
      obtain ⟨g,gg⟩ := both
      obtain ⟨gp,gr⟩ := mem_inter.mp gg
      have sq : Y 2⊆X 1 := subX _ 2 (by decide) y2x0 h.symm
      have qr : X 2⊆Y 0 := subY _ 2 (by decide) x2y1 h
      have gns : g∉Y 2 := fun gs => disjoint_left.mp (full_disjoint Y c.fullY (by decide : (0:Agent)≠2)) gr gs
      have gnq : g∉X 2 := fun gq => disjoint_left.mp (full_disjoint X c.fullX (by decide : (1:Agent)≠2)) gp gq
      have s : Y 2⊆(X 1).erase g := fun t h => mem_erase.mpr ⟨fun e => gns (e ▸ h),sq h⟩
      have q : X 2⊆(Y 0).erase g := fun t h => mem_erase.mpr ⟨fun e => gnq (e ▸ h),qr h⟩
      have one := original_head_strict v c.pos X c.fullX c.fairX 2 1 (by decide) (c.gen 2) g gp
      have two := original_head_strict v c.pos Y c.fullY c.fairY 2 0 (by decide) (c.gen 2) g gr
      have priceS := (val_mono (v 2) (fun t=>(c.pos 2 t).le) s).trans_lt one
      have priceQ := (val_mono (v 2) (fun t=>(c.pos 2 t).le) q).trans_lt two
      exact (lt_asymm priceS) priceQ

end AllocationTheory.AllInventory
