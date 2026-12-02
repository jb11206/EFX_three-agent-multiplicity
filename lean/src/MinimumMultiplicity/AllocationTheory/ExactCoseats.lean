import MinimumMultiplicity.AllocationTheory.CrossingBankExact

namespace AllocationTheory.AllInventory

open Finset
open AllocationTheory.CrossingScalar (Pays)
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

def OnlyCoseats (v : Price) (K : Finset G) (Listed : Finset G → Prop) : Prop :=
  ∀ Z : Bills, Full Z → EFX v Z → (∃ i, Z i = K) → ∀ i, Listed (Z i)

theorem changing_primary_forbids_repeated_pair (v : Price) (X Y : Bills)
    (exhaust : ∀ Z : Bills, Full Z → EFX v Z → Z = X ∨ Z = Y)
    (move : X 0 ≠ Y 0) : ∀ K, ¬ TwoWith v K := by
  intro K h
  obtain ⟨P,Q,fp,ep,fq,eq,pk,qk,neq⟩ := h
  rcases exhaust P fp ep with rfl | rfl <;>
    rcases exhaust Q fq eq with rfl | rfl
  · exact neq rfl
  · exact move (pk.trans qk.symm)
  · exact move (qk.trans pk.symm)
  · exact neq rfl

theorem expensive_exact_floor_displays_coseat
    (v : Price) (hp : Positive v) {b : ℝ} (max : MaximalPotential v b)
    (norep : ∀ T, ¬TwoWith v T) (K D E : Finset G)
    (c : FloorTrim.Cut univ K D E) (same : val (v 0) K = b) (hi : b < val (v 0) D)
    (i : Agent) (i0 : i ≠ 0) (payK : Pays (v i) E K) (payD : Pays (v i) E D) :
    ∃ Z : Bills, Full Z ∧ EFX v Z ∧ (∃ a : Agent, Z a = K) ∧
      ∃ j : Agent, Z j ⊆ D ∧ b < val (v 0) (Z j) := by
  obtain ⟨T,R,td,ad,pot,ht⟩ :=
    trim_to_maximal_stock v hp max K D E c same hi i i0 payK payD
  have cmp : val (v 0) K < val (v 0) T := same ▸ ht
  rcases trimmed_stock_exits v hp max K T R ad pot cmp with ⟨r,fair⟩ | pair
  · let W : Bills := ![K,T,R]
    have atK : (reorder W r) (r.symm 0) = K := by simp [reorder,W]
    have atT : (reorder W r) (r.symm 1) = T := by simp [reorder,W]
    exact ⟨reorder W r,full_reorder W ad.1 r,fair,⟨r.symm 0,atK⟩,
      r.symm 1,atT.symm ▸ td,atT.symm ▸ ht⟩
  · exact False.elim (norep T pair)

theorem paid_coseat_at_exact_floor (v : Price) (hp : Positive v)
    {b : ℝ} (max : MaximalPotential v b) (norep : ∀ T, ¬TwoWith v T)
    (K D E : Finset G) (c : FloorTrim.Cut univ K D E) (same : val (v 0) K = b)
    (i : Agent) (i0 : i ≠ 0) (payK : Pays (v i) E K) (payD : Pays (v i) E D)
    (Listed : Finset G → Prop) (known : OnlyCoseats v K Listed)
    (avoid : ∀ T, Listed T → b < val (v 0) T → ¬T ⊆ D) :
    val (v 0) D ≤ b := by
  by_contra! hi
  obtain ⟨Z,full,fair,atK,j,rare,gt⟩ :=
    expensive_exact_floor_displays_coseat v hp max norep K D E c same hi i i0 payK payD
  exact avoid _ (known Z full fair atK j) gt rare

theorem stable_seat_with_coseat_catalogue
    (v : Price) (hp : Positive v) {b : ℝ} (max : MaximalPotential v b)
    (norep : ∀ T, ¬TwoWith v T) (K U V : Finset G)
    (full : Full (![K,U,V] : Bills)) (atLeast : b ≤ val (v 0) K)
    (payU : Accepts v 1 ![K,U,V] 1) (payV : Accepts v 2 ![K,U,V] 2)
    (Listed : Finset G → Prop) (known : OnlyCoseats v K Listed)
    (uAvoid : ∀ T, Listed T → b < val (v 0) T → ¬T ⊆ U)
    (vAvoid : ∀ T, Listed T → b < val (v 0) T → ¬T ⊆ V) :
    EFX v (![K,U,V] : Bills) := by
  rcases eq_or_lt_of_le atLeast with same | hi
  · let c := full_cut_interface K U V full
    let sw : FloorTrim.Cut univ K V U :=
      ⟨c.fe,c.fd,c.de.symm,by rw [union_assoc, union_comm V U, ←union_assoc]; exact c.full⟩
    have lu : val (v 0) U ≤ b :=
      paid_coseat_at_exact_floor v hp max norep K U V c same.symm 2 (by decide)
        (payV 0) (payV 1) Listed known uAvoid
    have lv : val (v 0) V ≤ b :=
      paid_coseat_at_exact_floor v hp max norep K V U sw same.symm 1 (by decide)
        (payU 0) (payU 2) Listed known vAvoid
    have bk : Accepts v 0 ![K,U,V] 0 := by
      apply favorite_accepts _ (fun i g => (hp i g).le)
      intro i
      fin_cases i
      · exact le_rfl
      · exact lu.trans atLeast
      · exact lv.trans atLeast
    intro i
    fin_cases i
    · exact bk
    · exact payU
    · exact payV
  · exact strict_crossing_bank_lifts v hp max K U V full hi payU payV

theorem unique_bank_coseats (v : Price) (K F P : Finset G)
    (Y : Bills) (miss : ∀ i, Y i ≠ K)
    (exhaust : ∀ Z : Bills, Full Z → EFX v Z → Z = ![K,F,P] ∨ Z = Y) :
    OnlyCoseats v K (BankListed K {(F,P)}) := by
  intro Z full fair displays i
  rcases exhaust Z full fair with rfl | rfl
  · fin_cases i
    · exact Or.inl rfl
    · exact Or.inr ⟨(F,P),by simp,Or.inl rfl⟩
    · exact Or.inr ⟨(F,P),by simp,Or.inr rfl⟩
  · obtain ⟨j,hj⟩ := displays
    exact False.elim (miss j hj)

theorem crossing_bank_coseat_catalogue_contradiction
    (v : Price) (hp : Positive v) {b : ℝ} (max : MaximalPotential v b)
    (norep : ∀ T, ¬TwoWith v T)
    (K D E L R : Finset G) (bank : K.Nonempty)
    (old : Finset (Finset G × Finset G))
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
    (known : OnlyCoseats v K (BankListed K old)) : False := by
  obtain ⟨U,V,full,paidU,paidV,nU,nV⟩ :=
    crossing_bank_outsiders v hp K D E L R bank old cross cover h f d₀ e₀
      oldHeads bankHeadB bankHeadC lr parts payL payR
  have fair := stable_seat_with_coseat_catalogue v hp max norep K U V full atLeast
    paidU paidV (BankListed K old) known (fun T h _ => nU T h) (fun T h _ => nV T h)
  exact nU U (known ![K,U,V] full fair ⟨0,rfl⟩ 1) (fun _ hx => hx)

end AllocationTheory.AllInventory
