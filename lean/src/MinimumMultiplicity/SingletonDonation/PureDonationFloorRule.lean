import MinimumMultiplicity.SingletonDonation.PureDonationMain
import MinimumMultiplicity.AllocationTheory.FloorTrim

namespace AllocationTheory.BareSpecial
open Finset AllocationTheory.AllInventory
open AllocationTheory.CrossingScalar (Pays)
open AllocationTheory.FloorTrim (Cut)
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Pay" => Price
local notation "Bills" => (Agent → Finset G)
local notation "Bundles" => Bills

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

theorem minimum_cut_le_maximal (v : Pay) (hp : Positive v) {b : ℝ} (max : MaximalPotential v b)
    (W : Bundles) (fw : Full W) : ∃ j, val (v 0) (W j)≤b := by
  by_contra! all
  obtain ⟨Y,ad,inc⟩ := rebalance_above v hp W fw b all
  obtain ⟨_,_,_,upper⟩ := max
  exact (not_lt_of_ge (upper Y ad)) inc

private theorem cutFull {F D E : Finset G} (c : Cut univ F D E) :
    Full (![F,D,E] : Bills) := by
  refine full_three F D E c.fd c.fe c.de ?_
  intro g
  have m : g ∈ F∪D∪E := by simp [c.full]
  rcases mem_union.mp m with h | h
  · rcases mem_union.mp h with f | d
    · exact Or.inl f
    · exact Or.inr (Or.inl d)
  · exact Or.inr (Or.inr h)

theorem trim_to_maximal_stock (v : Price) (p : Positive v) {b : ℝ}
    (max : MaximalPotential v b) (F D E : Finset G)
    (c : Cut univ F D E) (ef : val (v 0) F=b) (high : b<val (v 0) D)
    (j : Agent) (j0 : j≠0) (jf : Pays (v j) E F) (jd : Pays (v j) E D) :
    ∃ K R : Finset G, K⊆D ∧
      Admissible v (![F,K,R] : Bills) ∧ potential v (![F,K,R] : Bills)=b ∧
      b<val (v 0) K := by
  have up (F D E : Finset G) (ci : Cut univ F D E) :
      val (v 0) F≤b ∨ val (v 0) D≤b ∨ val (v 0) E≤b := by
    obtain ⟨t,ht⟩ := minimum_cut_le_maximal v p max _ (cutFull ci)
    fin_cases t
    · exact Or.inl ht
    · exact Or.inr (Or.inl ht)
    · exact Or.inr (Or.inr ht)
  obtain ⟨K,R,kd,cr,kh,fk,fr,kf,kr,rF,rK⟩ :=
    FloorTrim.trim (v 0) (v j) (p 0) (fun x => (p j x).le) univ F D E b c ef high up jf jd
  let T : Bills := ![F,K,R]
  have FullT : Full T := cutFull cr
  have aF : Accepts v 0 T 0 := by
    intro q g mem
    fin_cases q
    · exact val_erase_le (v 0) (fun x => (p 0 x).le) g F mem
    · exact fk g mem
    · exact fr g mem
  have aK : Accepts v 0 T 1 := by
    intro q g mem
    fin_cases q
    · exact kf g mem
    · exact val_erase_le (v 0) (fun x => (p 0 x).le) g K mem
    · exact kr g mem
  have ac : Accepts v j T 2 := by
    intro q g mem
    fin_cases q
    · exact rF g mem
    · exact rK g mem
    · exact val_erase_le (v j) (fun x => (p j x).le) g R mem
  have out : Accepts v 1 T 2 ∨ Accepts v 2 T 2 := by
    fin_cases j
    · exact False.elim (j0 rfl)
    · exact Or.inl ac
    · exact Or.inr ac
  change b < val (v 0) K at kh
  have pot : potential v T=b := by
    change min (val (v 0) F) (val (v 0) K)=b
    rw [ef,min_eq_left kh.le]
  exact ⟨K,R,kd,⟨FullT,aF,aK,out⟩,pot,kh⟩

theorem trimmed_stock_exits (v : Price) (p : Positive v) {b : ℝ}
    (max : MaximalPotential v b) (F K R : Finset G)
    (ad : Admissible v (![F,K,R] : Bills)) (pot : potential v (![F,K,R] : Bills)=b)
    (orders : val (v 0) F<val (v 0) K) :
    (∃ p' : Equiv.Perm Agent, EFX v (reorder (![F,K,R] : Bills) p')) ∨ TwoWith v K := by
  let T : Bills := ![F,K,R]
  have bound : ∀ Y, Admissible v Y → potential v Y≤potential v T := by
    obtain ⟨_,_,_,best⟩ := max
    intro Y hy
    exact (best Y hy).trans_eq pot.symm
  by_cases matchP : MatchingPattern (fun i j => Accepts v i T j)
  · left
    rcases matchP with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
    · exact ⟨Equiv.ofBijective ![0,1,2] (by decide),fair_reordered v T _
        (by intro i;fin_cases i <;> assumption)⟩
    · exact ⟨Equiv.ofBijective ![0,2,1] (by decide),fair_reordered v T _
        (by intro i;fin_cases i <;> assumption)⟩
    · exact ⟨Equiv.ofBijective ![1,0,2] (by decide),fair_reordered v T _
        (by intro i;fin_cases i <;> assumption)⟩
    · exact ⟨Equiv.ofBijective ![1,2,0] (by decide),fair_reordered v T _
        (by intro i;fin_cases i <;> assumption)⟩
  · right
    have ordered : val (v 0) (T 0)<val (v 0) (T 1) := orders
    obtain ⟨g,t,dg,dt⟩ := terminal_data v p T ad ordered bound matchP
    exact two_in_terminal_middle v p T ad ordered bound dg dt

def OnlyCoseats (v : Price) (K : Finset G) (Listed : Finset G → Prop) : Prop :=
  ∀ Z : Bills, Full Z → EFX v Z → (∃ i, Z i = K) → ∀ i, Listed (Z i)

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

theorem exact_bank_pays_rival_if_no_proper_high_coseat (v : Price) (hp : Positive v)
    {b : ℝ} (mx : MaximalPotential v b) (norep : ∀ T, ¬TwoWith v T)
    (K D E : Finset G) (c : FloorTrim.Cut univ K D E)
    (same : val (v 0) K = b) (j : Agent) (j0 : j ≠ 0)
    (jk : Pays (v j) E K) (jd : Pays (v j) E D)
    (Listed : Finset G → Prop) (known : OnlyCoseats v K Listed)
    (avoid : ∀ T, Listed T → b < val (v 0) T → ¬ T ⊂ D) :
    Pays (v 0) K D := by
  intro g gg
  by_contra! h
  have above : b < val (v 0) (D.erase g) := same ▸ h
  let U := D.erase g
  let V := insert g E
  have nJ := fun x => (hp j x).le
  have full : FloorTrim.Cut univ K U V := by
    refine ⟨c.fd.mono_right (erase_subset _ _),?_,?_,?_⟩
    · refine disjoint_left.mpr ?_
      intro t tk tv
      rcases mem_insert.mp tv with rfl | e
      · exact disjoint_left.mp c.fd tk gg
      · exact disjoint_left.mp c.fe tk e
    · refine disjoint_left.mpr ?_
      intro t tu tv
      rcases mem_insert.mp tv with rfl | e
      · exact (mem_erase.mp tu).1 rfl
      · exact disjoint_left.mp c.de (mem_erase.mp tu).2 e
    · rw [←c.full]
      ext t
      by_cases tg : t=g
      · subst t; simp [U,V,gg]
      · simp [U,V,tg]
  have ggrow := val_mono (v j) nJ (subset_insert g E)
  have payK : Pays (v j) V K := fun t tt => (jk t tt).trans ggrow
  have payU : Pays (v j) V U := by
    intro t tt
    exact (head_mono (v j) nJ (erase_subset g D) t).trans
      ((jd t (mem_erase.mp tt).2).trans ggrow)
  obtain ⟨Z,fz,ef,bank,i,sub,hi⟩ :=
    expensive_exact_floor_displays_coseat v hp mx norep K U V full same above j j0 payK payU
  have proper : Z i ⊂ D := ssubset_iff_exists_subset_erase.mpr ⟨g,gg,sub⟩
  exact avoid _ (known Z fz ef bank i) hi proper

theorem literal_stable_seat_with_proper_coseat_catalogue
    (v : Price) (hp : Positive v) {b : ℝ} (mx : MaximalPotential v b)
    (norep : ∀ T, ¬TwoWith v T) (K U V : Finset G)
    (full : Full (![K,U,V] : Bills)) (floor : b ≤ val (v 0) K)
    (u : Accepts v 1 ![K,U,V] 1) (v' : Accepts v 2 ![K,U,V] 2)
    (Listed : Finset G → Prop) (known : OnlyCoseats v K Listed)
    (uAvoid : ∀ T, Listed T → b < val (v 0) T → ¬ T ⊂ U)
    (vAvoid : ∀ T, Listed T → b < val (v 0) T → ¬ T ⊂ V) :
    EFX v (![K,U,V] : Bills) := by
  rcases eq_or_lt_of_le floor with same | hi
  · let c := full_cut_interface K U V full
    let sw : FloorTrim.Cut univ K V U :=
      ⟨c.fe,c.fd,c.de.symm,by rw [union_assoc, union_comm V U, ←union_assoc]; exact c.full⟩
    have lu : Pays (v 0) K U :=
      exact_bank_pays_rival_if_no_proper_high_coseat v hp mx norep K U V c
        same.symm 2 (by decide) (v' 0) (v' 1) Listed known uAvoid
    have lv : Pays (v 0) K V :=
      exact_bank_pays_rival_if_no_proper_high_coseat v hp mx norep K V U sw
        same.symm 1 (by decide) (u 0) (u 2) Listed known vAvoid
    have h : Accepts v 0 ![K,U,V] 0 := by
      intro i g gg
      fin_cases i
      · exact val_erase_le _ (fun x => (hp 0 x).le) _ _ gg
      · exact lu g gg
      · exact lv g gg
    intro i
    fin_cases i
    · exact h
    · exact u
    · exact v'
  · have u₀ :=
      (strict_potential_cap v hp mx K U V full 2 (Or.inr rfl) v').resolve_left (not_le_of_gt hi)
    let sw : Equiv.Perm Agent := Equiv.swap 1 2
    have eq : reorder (![K,U,V] : Bills) sw=(![K,V,U]:Bills) := by
      funext i;fin_cases i <;> rfl
    have ff : Full (![K,V,U]:Bills) := eq ▸ full_reorder _ full sw
    have paid : Accepts v 1 ![K,V,U] 2 := by
      intro i g gg
      fin_cases i
      · exact u 0 g gg
      · exact u 2 g gg
      · exact u 1 g gg
    have v₀ :=
      (strict_potential_cap v hp mx K V U ff 1 (Or.inl rfl) paid).resolve_left (not_le_of_gt hi)
    have h : Accepts v 0 ![K,U,V] 0 := by
      intro i g gg
      fin_cases i
      · exact val_erase_le _ (fun x=>(hp 0 x).le) g K gg
      · exact (val_erase_le _ (fun x=>(hp 0 x).le) g U gg).trans (u₀.trans hi.le)
      · exact (val_erase_le _ (fun x=>(hp 0 x).le) g V gg).trans (v₀.trans hi.le)
    exact (by intro i; fin_cases i; exact h; exact u; exact v' : EFX v ![K,U,V])

end AllocationTheory.BareSpecial

namespace AllocationTheory.Singletons
open Finset ValuationTools.FiniteRepricing
open AllocationTheory.AllInventory (Agent val)
local notation "A" => Agent

theorem actual_bare_bank_rule : BareSingletonCutLaw := by
  intro k v hp b mx norep H U V full atLeast hU hV listed known uAvoid vAvoid
  exact BareSpecial.literal_stable_seat_with_proper_coseat_catalogue
    v hp mx norep H U V full atLeast hU hV listed known uAvoid vAvoid

theorem weak_three_of_pure_donation
    {m : Nat} (hm : 3≤m) (v : A→Fin m→ℝ) (nn : Nonnegative v)
    {X Y : Fin m→A} (ne : X≠Y) (fx : Fair v X) (fy : Fair v Y)
    {g h : Fin m} (bare : packet X 2={h}) (donor : g∈packet X 0)
    (next : Y=fun t=>if t=g then 2 else X t)
    (donorAfter : 2≤((packet X 0).erase g).card)
    (bankWide : 2≤(packet X 1).card) : 3≤count v :=
  weak_three_of_pure_donation_of_rule actual_bare_bank_rule hm v nn ne fx fy
    bare donor next donorAfter bankWide

end AllocationTheory.Singletons
