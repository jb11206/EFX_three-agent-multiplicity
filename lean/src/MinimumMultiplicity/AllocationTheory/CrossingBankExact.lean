import MinimumMultiplicity.AllocationTheory.CrossingBankStrict
import MinimumMultiplicity.AllocationTheory.StableSeat

namespace AllocationTheory.AllInventory

open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)
local notation "CutList" => Finset (Finset G × Finset G)

theorem full_cut_interface (K U V : Finset G)
    (full : Full (![K,U,V] : Bills)) : FloorTrim.Cut univ K U V := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact full_disjoint ![K,U,V] full (i:=0) (j:=1) (by decide)
  · exact full_disjoint ![K,U,V] full (i:=0) (j:=2) (by decide)
  · exact full_disjoint ![K,U,V] full (i:=1) (j:=2) (by decide)
  · ext g
    simp only [mem_union, mem_univ, iff_true]
    obtain ⟨i,hi,_⟩ := full.2 g (by simp)
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi

theorem crossing_bank_lifts_at_floor (v : Price) (hp : Positive v)
    {b : ℝ} (max : MaximalPotential v b) (K U V : Finset G)
    (full : Full (![K,U,V] : Bills)) (atLeast : b ≤ val (v 0) K)
    (acceptU : Accepts v 1 ![K,U,V] 1) (acceptV : Accepts v 2 ![K,U,V] 2)
    (Listed : Finset G → Prop) (known : OnlyReceipts v Listed)
    (avoidU : ∀ T, Listed T → b < val (v 0) T → ¬ T ⊆ U)
    (avoidV : ∀ T, Listed T → b < val (v 0) T → ¬ T ⊆ V) :
    EFX v (![K,U,V] : Bills) := by
  apply stable_seat_with_catalogue v hp max K U V (full_cut_interface K U V full)
    atLeast acceptU acceptV Listed known
  · intro T contained listed
    exact le_of_not_gt (fun gt => avoidU T listed gt contained)
  · intro T contained listed
    exact le_of_not_gt (fun gt => avoidV T listed gt contained)

theorem crossing_bank_catalogue_contradiction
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
    (atLeast : b ≤ val (v 0) K)
    (known : OnlyReceipts v (BankListed K old)) : False := by
  obtain ⟨U,V,full,paidU,paidV,nU,nV⟩ :=
    crossing_bank_outsiders v hp K D E L R bank old cross cover h f d₀ e₀
      oldHeads bankHeadB bankHeadC lr parts payL payR
  have fair := crossing_bank_lifts_at_floor v hp max K U V full atLeast
    paidU paidV (BankListed K old) known (fun T h _ => nU T h) (fun T h _ => nV T h)
  exact nU U (known ![K,U,V] full fair 1) (fun _ hx => hx)

end AllocationTheory.AllInventory
