import MinimumMultiplicity.AllocationTheory.NoCommonPathNormalize
import MinimumMultiplicity.AllocationTheory.MovingSupportPlus

namespace AllocationTheory.AllInventory

open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

def Cheapest (w : G → ℝ) (P : Finset G) (x : G) : Prop :=
  x ∈ P ∧ ∀ g ∈ P, w x ≤ w g

theorem cheapest_gives_max_physical_head (w : G → ℝ) (P : Finset G)
    (x : G) (cheap : Cheapest w P x) :
    MaxPhysicalHead w P (val w (P.erase x)) := by
  refine ⟨⟨x,cheap.1,rfl⟩,?_⟩
  intro g gg
  have xEq := val_erase w x P cheap.1
  have gEq := val_erase w g P gg
  linarith [cheap.2 g gg]

theorem normalized_path_leaf_paid_Q (v : Price) {X Y : Bills} {b : Agent → ℝ}
    (path : NoCommonPurePath v X Y b) : Accepts v 0 X 2 := by
  obtain ⟨i,ii,g,_⟩ := path.att0
  have eq : i=2 := by
    fin_cases i
    · exact False.elim (ii rfl)
    · exact False.elim (path.no01 g)
    · rfl
  exact eq ▸ g

theorem normalized_path_primary_zero (v : Price) {X Y : Bills} {b : Agent → ℝ}
    (path : NoCommonPurePath v X Y b) : MaximalPotential v (b 0) := by
  have e : rowPrice (Equiv.swap 0 0) v = v := by
    funext i g
    simp [rowPrice]
  exact e ▸ path.max 0

theorem leaf_first_outer_bid (v : Price) {X Y : Bills} {b : Agent → ℝ}
    (path : NoCommonPurePath v X Y b) (f q : G)
    (fmin : Cheapest (v 0) (X 0) f) (qQ : q ∈ X 2) :
    b 0 < val (v 0) ((X 0).erase f) + v 0 q := by
  obtain ⟨h,hh,_,headsQ⟩ := path.raw.leafHeadDom
  have hEq : h = val (v 0) ((X 0).erase f) := by
    obtain ⟨g,gg,ge⟩ := hh.1
    have old := hh.2 f fmin.1
    have newer := (cheapest_gives_max_physical_head (v 0) (X 0) f fmin).2 g gg
    linarith
  rw [path.raw.exactA]
  have sum := val_erase (v 0) q (X 2) qQ
  linarith [headsQ q qQ]

theorem normalized_marked_pair_fee (v : Price) (hp : Positive v)
    {X Y : Bills} {b : Agent → ℝ} (path : NoCommonPurePath v X Y b)
    (nonbare : 2 ≤ (X 0).card)
    (f q d : G) (fmin : Cheapest (v 0) (X 0) f)
    (qmin : Cheapest (v 2) (X 2) q)
    (dmin : Cheapest (v 0) ((X 2).erase q) d) :
    v 0 q + v 0 d < v 0 f := by
  let F := X 0
  let P := X 1
  let Q := X 2
  let s := senderRotation
  let w := rowPrice s v
  let Y' := reorder Y s
  have xr : reorder X s = (![P,Q,F] : Bills) := by
    funext i; fin_cases i <;> rfl
  have old : ExhaustivePair w (![P,Q,F] : Bills) Y' := xr ▸ path.old.relabel s
  have hp' : Positive w := fun i=>hp (s i)
  have rig : RigidOn w 1 ![P,Q,F] := xr ▸ (rigid_rotate_iff v s X 1).mpr path.rigid
  have alt : Accepts w 2 ![P,Q,F] 1 := xr ▸
    (rigid_accepts_row_rename v s X 2 1).mpr (normalized_path_leaf_paid_Q v path)
  have max : MaximalPotential w (b 1) :=
    maximal_same_primary_reorder v (Equiv.swap 0 1) s rfl (path.max 1)
  have floor : b 1 ≤ val (w 0) P := le_of_eq path.raw.exactB
  have missing : ∀ i, Y' i ≠ P := fun i h => path.none 1 (s i) h.symm
  have fNE : (F.erase f).Nonempty := by
    apply card_pos.mp
    have ff := card_erase_add_one (s:=F) fmin.1
    change 2 ≤ F.card at nonbare
    omega
  have qNE : (Q.erase q).Nonempty := ⟨d,dmin.1⟩
  have fq := full_disjoint X path.old.fullX (i:=0) (j:=2) (by decide)
  have off : q ∉ F := fun h => disjoint_left.mp fq h qmin.1
  have off' : q ∉ F.erase f := fun t => off (mem_erase.mp t).2
  have ff := cheapest_gives_max_physical_head (v 0) F f fmin
  have qm := cheapest_gives_max_physical_head (v 2) Q q qmin
  have leafbid : val (v 0) Q < val (v 0) (insert q (F.erase f)) := by
    rw [val_insert (v 0) q _ off']
    have p := leaf_first_outer_bid v path f q fmin qmin.1
    rw [path.raw.exactA] at p
    linarith
  have hQ : val (v 0) (F.erase f) ≤ val (v 0) Q :=
    normalized_path_leaf_paid_Q v path 0 f fmin.1
  obtain ⟨h,hh,hP,_⟩ := path.raw.leafHeadDom
  have hEq : h = val (v 0) (F.erase f) := by
    obtain ⟨g,gg,ge⟩ := hh.1
    have old := hh.2 f fmin.1
    have newer := ff.2 g gg
    linarith
  have payK : ∀ a ∈ P, val (w 2) (P.erase a) ≤ val (w 2) (insert q (F.erase f)) := by
    intro a ap
    have bh := hP a ap
    rw [hEq] at bh
    exact bh.le.trans (val_mono _ (fun g => (hp 0 g).le) (subset_insert _ _))
  have veto := rigid_swap_forces_leaf_rival_failure w hp' max P Q F Y' old missing floor
    rig alt q f qmin.1 fmin.1 fNE qNE qm payK
  obtain ⟨_,u,uu,cash⟩ := actual_swap_forces_marked_pair_fee (v 0)
    (fun g => (hp 0 g).le) F Q fq f q fmin.1 qmin.1 fNE qNE ff hQ leafbid veto
  have k := dmin.2 u uu
  linarith

theorem normalized_marked_shadow (v : Price) (hp : Positive v)
    {X Y : Bills} {b : Agent → ℝ} (path : NoCommonPurePath v X Y b)
    (nonbare : 2 ≤ (X 0).card)
    (f q d : G) (fmin : Cheapest (v 0) (X 0) f)
    (qmin : Cheapest (v 2) (X 2) q) (dmin : Cheapest (v 0) ((X 2).erase q) d) :
    let U := insert q ((X 0).erase f)
    let W := insert f (((X 2).erase q).erase d)
    let V := insert d (X 1)
    b 0 < val (v 0) U ∧ b 0 < val (v 0) W ∧ val (v 0) V ≤ b 0 ∧
      ∀ i : Agent, i ≠ 0 → ¬ Accepts v i ![U,W,V] 2 := by
  dsimp only
  let F := X 0
  let P := X 1
  let Q := X 2
  let Z := (Q.erase q).erase d
  let U := insert q (F.erase f)
  let W := insert f Z
  let V := insert d P
  have fq := full_disjoint X path.old.fullX (i:=0) (j:=2) (by decide)
  have qa : q ∉ F.erase f := fun h => disjoint_left.mp fq (mem_erase.mp h).2 qmin.1
  have fb : f ∉ Z := fun h => disjoint_left.mp fq fmin.1 (mem_erase.mp (mem_erase.mp h).2).2
  have au : b 0 < val (v 0) U := by
    have bid := leaf_first_outer_bid v path f q fmin qmin.1
    change b 0 < val (v 0) (insert q (F.erase f))
    rw [val_insert _ _ _ qa]
    linarith
  have raw := normalized_marked_pair_fee v hp path nonbare f q d fmin qmin dmin
  have aw : b 0 < val (v 0) W := by
    have eq1 := val_erase (v 0) q Q qmin.1
    have eq2 := val_erase (v 0) d (Q.erase q) dmin.1
    change b 0 < val (v 0) (insert f Z)
    rw [val_insert _ _ _ fb,path.raw.exactA]
    change val (v 0) Q < v 0 f + val (v 0) ((Q.erase q).erase d)
    linarith
  have dQ := (mem_erase.mp dmin.1).2
  have neq := (mem_erase.mp dmin.1).1.symm
  have old : Full (![F,P,Q] : Bills) := (bills_vector_cases X) ▸ path.old.fullX
  have full : Full (![U,W,V] : Bills) := shadow_full F P Q old f q d fmin.1 qmin.1 dQ neq
  have mx := normalized_path_primary_zero v path
  have cv : val (v 0) V ≤ b 0 := by
    obtain ⟨i,yes⟩ := minimum_cut_le_maximal v hp mx ![U,W,V] full
    fin_cases i
    · exact False.elim ((not_lt_of_ge yes) au)
    · exact False.elim ((not_lt_of_ge yes) aw)
    · exact yes
  exact ⟨au,aw,cv,fun i nz yes =>
    outsider_two_high_cap v hp mx U W V full i nz yes ⟨au,aw⟩⟩

end AllocationTheory.AllInventory
