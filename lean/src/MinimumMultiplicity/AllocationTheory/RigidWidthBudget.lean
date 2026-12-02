import MinimumMultiplicity.AllocationTheory.CrossedLeafCash

namespace AllocationTheory.AllInventory

open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

theorem one_bank_crossing_paid_impossible (v : Price) (hp : Positive v)
    {b : ℝ} (mx : MaximalPotential v b)
    (K Q F D E : Finset G) (Y : Bills)
    (old : ExhaustivePair v (![K,Q,F] : Bills) Y) (miss : ∀ i, Y i ≠ K)
    (floor : b ≤ val (v 0) K) (cross : CrossingScalar.Cross Q F D E)
    (c : Accepts v 1 ![K,D,E] 1) (a : Accepts v 2 ![K,D,E] 2) : False := by
  have cf := one_old_crossing cross (bank_pool_old_complement K Q F old.fullX)
  have cut : Full (![K,D,E] : Bills) := full_from_bank_pool cf.separate cf.full
  have w := cf.no_old_containment (Q,F) (mem_singleton_self _)
  have kD := full_disjoint ![K,D,E] cut (i:=0) (j:=1) (by decide)
  have kE := full_disjoint ![K,D,E] cut (i:=0) (j:=2) (by decide)
  obtain ⟨g,gK⟩ := nonempty_receipts v hp _ old.fullX old.fairX 0
  have avoid (U : Finset G) (dis : Disjoint K U) (aq : ¬Q ⊆ U) (af : ¬F ⊆ U)
      (T : Finset G) (listed : BankListed K {(Q,F)} T) : ¬T ⊆ U := by
    rcases listed with rfl | ⟨J,t,e⟩
    · exact fun sub => disjoint_left.mp dis gK (sub gK)
    · have hJ : J = (Q,F) := mem_singleton.mp t
      subst J
      rcases e with rfl | rfl
      · exact aq
      · exact af
  have fair := stable_seat_with_coseat_catalogue v hp mx
    (old.no_repeat_zero (Ne.symm (miss 0))) K D E cut floor c a
    (BankListed K {(Q,F)}) (unique_bank_coseats v K Q F Y miss old.exhaust)
    (fun T h _ => avoid D kD w.1 w.2.2.1 T h)
    (fun T h _ => avoid E kE w.2.1 w.2.2.2 T h)
  rcases old.exhaust _ cut fair with x | y
  · have eq : D = Q := congrFun x 1
    have sub : Q ⊆ D := fun _ hx => by rwa [eq]
    exact w.1 sub
  · exact miss 0 (congrFun y 0).symm

theorem rigid_swap_paid_at_rigid (v : Price) (hp : Positive v)
    {b : ℝ} (mx : MaximalPotential v b)
    (K Q F : Finset G) (Y : Bills)
    (old : ExhaustivePair v (![K,Q,F] : Bills) Y) (miss : ∀ i, Y i ≠ K)
    (floor : b ≤ val (v 0) K) (rigid : RigidOn v 1 ![K,Q,F])
    (alt : Accepts v 2 ![K,Q,F] 1) (q f : G) (qQ : q ∈ Q) (fF : f ∈ F)
    (nF : (F.erase f).Nonempty) (nQ : (Q.erase q).Nonempty)
    (qm : MaxPhysicalHead (v 1) Q (val (v 1) (Q.erase q))) :
    Accepts v 1 ![K,insert f (Q.erase q),insert q (F.erase f)] 1 := by
  let D := insert f (Q.erase q)
  let E := insert q (F.erase f)
  let H := val (v 1) (Q.erase q)
  have nC := fun g => (hp 1 g).le
  have cd := full_disjoint ![K,Q,F] old.fullX (i:=1) (j:=2) (by decide)
  have qF : q ∉ F := fun l => disjoint_left.mp cd qQ l
  have gain : H ≤ val (v 1) D :=
    val_mono _ nC (subset_insert f (Q.erase q))
  have Cbank : val (v 1) K < H :=
    rigid_max_head_above_others v hp ![K,Q,F] 1 rigid qm 0 (by decide)
  have Cfull : val (v 1) F < H :=
    rigid_max_head_above_others v hp ![K,Q,F] 1 rigid qm 2 (by decide)
  obtain ⟨h,hm⟩ := max_physical_head_exists (v 1) F
    (nonempty_receipts v hp _ old.fullX old.fairX 2)
  obtain ⟨t,tF,teq⟩ := hm.1
  have nt : (F.erase t).Nonempty := by
    obtain ⟨x,hx⟩ := nF
    by_cases ft : f=t
    · exact ⟨x,ft ▸ hx⟩
    · exact ⟨f,mem_erase.mpr ⟨ft,fF⟩⟩
  have budget := rigid_crossed_c_budget v hp mx K Q F Y old miss floor rigid alt
    q t qQ tF nt nQ qm
  have hC : h + v 1 q ≤ H := teq ▸ budget
  have out : E ⊆ insert q F := by
    intro g hg
    rcases mem_insert.mp hg with rfl | gg
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_erase.mp gg).2
  intro i g hg;fin_cases i
  · exact ((val_erase_le _ nC _ _ hg).trans Cbank.le).trans gain
  · exact val_erase_le _ nC _ _ hg
  · exact (head_mono (v 1) nC out g).trans
      ((added_head_bound (v 1) F q qF hm g (out hg)).trans
        ((max_le Cfull.le hC).trans gain))

theorem rigid_swap_forces_leaf_rival_failure (v : Price) (hp : Positive v)
    {b : ℝ} (mx : MaximalPotential v b)
    (K Q F : Finset G) (Y : Bills)
    (old : ExhaustivePair v (![K,Q,F] : Bills) Y) (miss : ∀ i, Y i ≠ K)
    (floor : b ≤ val (v 0) K) (rigid : RigidOn v 1 ![K,Q,F])
    (alt : Accepts v 2 ![K,Q,F] 1) (q f : G) (qQ : q ∈ Q) (fF : f ∈ F)
    (nF : (F.erase f).Nonempty) (nQ : (Q.erase q).Nonempty)
    (qm : MaxPhysicalHead (v 1) Q (val (v 1) (Q.erase q)))
    (bankHead : ∀ g ∈ K,
      val (v 2) (K.erase g) ≤ val (v 2) (insert q (F.erase f))) :
    ∃ g ∈ insert f (Q.erase q),
      val (v 2) (insert q (F.erase f)) < val (v 2) ((insert f (Q.erase q)).erase g) := by
  by_contra! no
  have qf := full_disjoint ![K,Q,F] old.fullX (i:=1) (j:=2) (by decide)
  let D := insert f (Q.erase q)
  let E := insert q (F.erase f)
  have cross := physical_single_swap_cross Q F qf q f qQ fF nQ nF
  have pp := rigid_swap_paid_at_rigid v hp mx K Q F Y old miss floor rigid alt
    q f qQ fF nF nQ qm
  have nA := fun x => (hp 2 x).le
  have ae : Accepts v 2 ![K,D,E] 2 := by
    intro i g hg;fin_cases i
    · exact bankHead g hg
    · exact no g hg
    · exact val_erase_le _ nA _ _ hg
  exact one_bank_crossing_paid_impossible v hp mx K Q F D E Y old miss floor
    cross pp ae

end AllocationTheory.AllInventory
