import MinimumMultiplicity.AllocationTheory.ShadowRigid
import MinimumMultiplicity.AllocationTheory.ManyCrossing

namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)
local notation "CutList" => Finset (Finset G × Finset G)

def bankPool (K : Finset G) : Finset G := univ \ K

def BankListed (K : Finset G) (old : CutList) (P : Finset G) : Prop :=
  P = K ∨ ∃ T ∈ old, P = T.1 ∨ P = T.2

theorem crossing_bank_outsiders (v : Price) (hp : Positive v)
    (K D E L R : Finset G) (bank : K.Nonempty) (old : CutList)
    (cross : ManyCrossing.CrossFamily (bankPool K) old D E)
    (cover : ∀ T ∈ old, T.1 ∪ T.2 = bankPool K)
    (h f : ℝ) (d₀ : h < val (v 1) D) (e₀ : h < val (v 1) E)
    (oldHeads : ∀ T ∈ old,
      (∀ g ∈ T.1, val (v 1) (T.1.erase g) ≤ h) ∧
      (∀ g ∈ T.2, val (v 1) (T.2.erase g) ≤ h))
    (bankHeadB : ∀ g ∈ K, val (v 1) (K.erase g) ≤ h)
    (bankHeadC : ∀ g ∈ K, val (v 2) (K.erase g) ≤ f)
    (lr : Disjoint L R) (parts : L ∪ R = bankPool K)
    (payL : f ≤ val (v 2) L) (payR : f ≤ val (v 2) R) :
    ∃ U V, Full (![K,U,V] : Bills) ∧
       Accepts v 1 ![K,U,V] 1 ∧ Accepts v 2 ![K,U,V] 2 ∧
       (∀ T, BankListed K old T → ¬ T ⊆ U) ∧
       (∀ T, BankListed K old T → ¬ T ⊆ V) := by
  obtain ⟨U,V,cu,hu,hv,fc,paidB,paidC⟩ :=
    ManyCrossing.divide_choose_of_paid_split (v 1) (v 2) (hp 1)
      (fun t => (hp 2 t).le) (bankPool K) D E L R old cross h f d₀ e₀
      cover oldHeads lr parts payL payR
  have up : ∀ x ∈ U, x ∈ bankPool K := fun x hx => cu.full ▸ mem_union_left V hx
  have vp : ∀ x ∈ V, x ∈ bankPool K := fun x hx => cu.full ▸ mem_union_right U hx
  have dku : Disjoint K U :=
    disjoint_left.mpr fun x hk hu => (mem_sdiff.mp (up x hu)).2 hk
  have dkv : Disjoint K V :=
    disjoint_left.mpr fun x hk hv => (mem_sdiff.mp (vp x hv)).2 hk
  have full : Full (![K,U,V] : Bills) := by
    refine full_three K U V dku dkv cu.separate ?_
    intro g
    by_cases hk : g ∈ K
    · exact Or.inl hk
    · have hrest : g ∈ bankPool K := mem_sdiff.mpr ⟨mem_univ _,hk⟩
      exact Or.inr (mem_union.mp (cu.full.symm ▸ hrest))
  refine ⟨U,V,full,?_,?_,?_,?_⟩
  · intro j g hg
    fin_cases j
    · exact (bankHeadB g hg).trans hu.le
    · exact val_erase_le (v 1) (fun x => (hp 1 x).le) g U hg
    · exact paidB g hg
  · intro j g hg
    fin_cases j
    · exact (bankHeadC g hg).trans fc
    · exact paidC g hg
    · exact val_erase_le (v 2) (fun x => (hp 2 x).le) g V hg
  · intro T hT
    rcases hT with rfl | ⟨P,hP,h⟩
    · intro s
      obtain ⟨g,hg⟩ := bank
      exact disjoint_left.mp dku hg (s hg)
    · rcases h with rfl | rfl
      · exact (cu.no_old_containment P hP).1
      · exact (cu.no_old_containment P hP).2.2.1
  · intro T hT
    rcases hT with rfl | ⟨P,hP,h⟩
    · intro s
      obtain ⟨g,hg⟩ := bank
      exact disjoint_left.mp dkv hg (s hg)
    · rcases h with rfl | rfl
      · exact (cu.no_old_containment P hP).2.1
      · exact (cu.no_old_containment P hP).2.2.2

theorem strict_crossing_bank_lifts (v : Price) (hp : Positive v) {b : ℝ}
    (max : MaximalPotential v b) (K U V : Finset G)
    (full : Full (![K,U,V] : Bills)) (more : b < val (v 0) K)
    (aa : Accepts v 1 ![K,U,V] 1) (bb : Accepts v 2 ![K,U,V] 2) :
    EFX v (![K,U,V] : Bills) := by
  have u₀ : val (v 0) U ≤ b := by
    by_contra! u1
    exact outsider_two_high_cap v hp max K U V full 2 (by decide) bb ⟨more,u1⟩
  have fs : Full (![K,V,U] : Bills) := by
    have dkv : Disjoint K V := full_disjoint ![K,U,V] full (i:=0) (j:=2) (by decide)
    have dku : Disjoint K U := full_disjoint ![K,U,V] full (i:=0) (j:=1) (by decide)
    have dvu : Disjoint V U := full_disjoint ![K,U,V] full (i:=2) (j:=1) (by decide)
    refine full_three K V U dkv dku dvu ?_
    intro g
    obtain ⟨j,h,_⟩ := full.2 g (by simp)
    fin_cases j
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have aps : Accepts v 1 ![K,V,U] 2 := by
    intro j g hg
    fin_cases j
    · exact aa 0 g hg
    · exact aa 2 g hg
    · exact aa 1 g hg
  have v₀ : val (v 0) V ≤ b := by
    by_contra! v1
    exact outsider_two_high_cap v hp max K V U fs 1 (by decide) aps ⟨more,v1⟩
  have ca : Accepts v 0 ![K,U,V] 0 := by
    have nn := fun g => (hp 0 g).le
    intro j g hg
    fin_cases j
    · exact val_erase_le (v 0) nn g K hg
    · exact (val_erase_le (v 0) nn g U hg).trans (u₀.trans more.le)
    · exact (val_erase_le (v 0) nn g V hg).trans (v₀.trans more.le)
  intro i
  fin_cases i
  · exact ca
  · exact aa
  · exact bb

theorem strict_crossing_bank_catalogue_contradiction
    (v : Price) (hp : Positive v) {b : ℝ} (max : MaximalPotential v b)
    (K D E L R : Finset G) (bank : K.Nonempty) (old : CutList)
    (cross : ManyCrossing.CrossFamily (bankPool K) old D E)
    (cover : ∀ T ∈ old, T.1 ∪ T.2 = bankPool K)
    (h f : ℝ) (d₀ : h < val (v 1) D) (e₀ : h < val (v 1) E)
    (oldHeads : ∀ T ∈ old,
      (∀ g ∈ T.1, val (v 1) (T.1.erase g) ≤ h) ∧
      (∀ g ∈ T.2, val (v 1) (T.2.erase g) ≤ h))
    (bankHeadB : ∀ g ∈ K, val (v 1) (K.erase g) ≤ h)
    (bankHeadC : ∀ g ∈ K, val (v 2) (K.erase g) ≤ f)
    (lr : Disjoint L R) (parts : L ∪ R = bankPool K)
    (payL : f ≤ val (v 2) L) (payR : f ≤ val (v 2) R)
    (more : b < val (v 0) K)
    (known : ∀ Z : Bills, Full Z → EFX v Z → ∀ i, BankListed K old (Z i)) :
    False := by
  obtain ⟨U,V,full,paidU,paidV,avoid,_⟩ :=
    crossing_bank_outsiders v hp K D E L R bank old cross cover h f d₀ e₀
      oldHeads bankHeadB bankHeadC lr parts payL payR
  have fair := strict_crossing_bank_lifts v hp max K U V full more paidU paidV
  exact avoid U (known ![K,U,V] full fair 1) (fun _ hx => hx)

end AllocationTheory.AllInventory
