import MinimumMultiplicity.ValuationTools.TwoCuts
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ValuationTools.FiniteRepricing
open Finset
open ValuationTools.TwoCuts (val)
noncomputable section
private theorem binary_erase_bound {S : Finset ℕ} {n : ℕ}
    (h : ∀ g ∈ S, g < n + 1) :
    ∀ g ∈ S.erase n, g < n := by
  intro g hg
  have hne := (Finset.mem_erase.mp hg).1
  have hlt := h g (Finset.mem_of_mem_erase hg)
  omega

private theorem binary_sum_lt_power (n : ℕ) (S : Finset ℕ)
    (h : ∀ g ∈ S, g < n) : (∑ g ∈ S, (2 : ℕ) ^ g) < (2 : ℕ) ^ n := by
  induction n generalizing S with
  | zero =>
      have he : S = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro g hg
        exact (Nat.not_lt_zero g) (h g hg)
      simp [he]
  | succ n ih =>
      have hs := ih (S.erase n) (binary_erase_bound h)
      by_cases hm : n ∈ S
      · have he := Finset.sum_erase_add S (fun g : ℕ => (2 : ℕ) ^ g) hm
        rw [pow_succ]
        omega
      · rw [Finset.erase_eq_of_notMem hm] at hs
        rw [pow_succ]
        omega

private theorem bounded_binary_sum_injective (n : ℕ) (S T : Finset ℕ)
    (hS : ∀ g ∈ S, g < n) (hT : ∀ g ∈ T, g < n)
    (hEq : (∑ g ∈ S, (2 : ℕ) ^ g) = ∑ g ∈ T, (2 : ℕ) ^ g) : S = T := by
  induction n generalizing S T with
  | zero =>
      have he (U : Finset ℕ) (hU : ∀ g ∈ U, g < 0) : U = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr (fun g hg => (Nat.not_lt_zero g) (hU g hg))
      rw [he S hS, he T hT]
  | succ n ih =>
      have hSb := binary_erase_bound hS
      have hTb := binary_erase_bound hT
      by_cases hs : n ∈ S <;> by_cases ht : n ∈ T
      · have es := Finset.sum_erase_add S (fun g : ℕ => (2 : ℕ) ^ g) hs
        have et := Finset.sum_erase_add T (fun g : ℕ => (2 : ℕ) ^ g) ht
        have hh := ih (S.erase n) (T.erase n) hSb hTb (by omega)
        rw [← Finset.insert_erase hs, ← Finset.insert_erase ht, hh]
      · have es := Finset.sum_erase_add S (fun g : ℕ => (2 : ℕ) ^ g) hs
        have et := binary_sum_lt_power n (T.erase n) hTb
        rw [Finset.erase_eq_of_notMem ht] at et
        omega
      · have es := binary_sum_lt_power n (S.erase n) hSb
        have et := Finset.sum_erase_add T (fun g : ℕ => (2 : ℕ) ^ g) ht
        rw [Finset.erase_eq_of_notMem hs] at es
        omega
      · rw [← Finset.erase_eq_of_notMem hs, ← Finset.erase_eq_of_notMem ht] at hEq ⊢
        exact ih (S.erase n) (T.erase n) hSb hTb hEq

theorem finite_positive_lower_bound {ι : Type*}
    (s : Finset ι) (f : ι → ℝ) :
    (∀ a ∈ s, 0 < f a) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ s, ε ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro _
      exact ⟨1, zero_lt_one, by simp⟩
  | @insert a s ha ih =>
      intro hf
      have hfa : 0 < f a := hf a (Finset.mem_insert_self a s)
      have hfs : ∀ b ∈ s, 0 < f b :=
        fun b hb => hf b (Finset.mem_insert_of_mem hb)
      obtain ⟨ε, hε, hbound⟩ := ih hfs
      refine ⟨min ε (f a), lt_min hε hfa, ?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hbound b hb)

variable {A G : Type} [Fintype A] [Fintype G] [DecidableEq A] [DecidableEq G]
def label (G : Type) [Fintype G] : G ↪ Nat :=
  (Fintype.equivFin G).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩
def binary (g : G) : ℝ := 2 ^ label G g
def weight (S : Finset G) : ℝ := val binary S
theorem positive_binary (g : G) : 0 < binary g := pow_pos (by norm_num) _
theorem weight_nonneg (S : Finset G) : 0 ≤ weight S :=
  Finset.sum_nonneg (fun g _ => (positive_binary g).le)
theorem weight_injective : Function.Injective (@weight G _) := by
  intro S T eq
  have natEq : (∑ g ∈ S, (2:Nat)^label G g) = ∑ g ∈ T, (2:Nat)^label G g := by
    change (∑ g ∈ S, (2:ℝ)^label G g) = ∑ g ∈ T, (2:ℝ)^label G g at eq
    exact_mod_cast eq
  have bound (Q : Finset G) : ∀ x ∈ Q.map (label G), x < Fintype.card G := by
    rintro x hx; obtain ⟨g,_,rfl⟩ := Finset.mem_map.mp hx
    exact ((Fintype.equivFin G) g).isLt
  apply Finset.map_injective (label G)
  apply bounded_binary_sum_injective (Fintype.card G) _ _ (bound S) (bound T)
  simpa only [Finset.sum_map] using natEq

def payment (v : A → G → ℝ) (i : A) (S : Finset G) := val (v i) S
def Nonnegative (v : A → G → ℝ) := ∀ i g, 0 ≤ v i g
def Positive (v : A → G → ℝ) := ∀ i g, 0 < v i g
def Generic (v : A → G → ℝ) := ∀ i : A, Function.Injective (payment v i)
def Preserves (v w : A → G → ℝ) := ∀ i S T, payment v i S < payment v i T → payment w i S < payment w i T
def bump (v : A → G → ℝ) (ε : ℝ) := fun i g => v i g + ε * binary g

theorem bump_payment (v : A → G → ℝ) (ε : ℝ) (i : A) (S : Finset G) :
    payment (bump v ε) i S = payment v i S + ε * weight S := by
  simp only [payment,weight,bump,TwoCuts.val,Finset.sum_add_distrib,Finset.mul_sum]

theorem one_scale (v : A → G → ℝ) : ∃ ε : ℝ, 0 < ε ∧ Preserves v (bump v ε) := by
  classical
  let bound (c : A × Finset G × Finset G) :=
    if payment v c.1 c.2.1 < payment v c.1 c.2.2 then
      (payment v c.1 c.2.2 - payment v c.1 c.2.1) / (weight c.2.1 + 1)
    else 1
  have pos (c : A × Finset G × Finset G) : 0 < bound c := by
    dsimp [bound]; split_ifs with h
    · exact div_pos (sub_pos.mpr h) (add_pos_of_nonneg_of_pos (weight_nonneg _) zero_lt_one)
    · exact zero_lt_one
  obtain ⟨ε,ep,cp⟩ := finite_positive_lower_bound univ bound (fun c _ => pos c)
  refine ⟨ε,ep,?_⟩
  intro i S T h
  have small : ε ≤ (payment v i T - payment v i S) / (weight S + 1) := by
    simpa only [bound, if_pos h] using cp (i,S,T) (mem_univ _)
  have pr := (le_div_iff₀ (add_pos_of_nonneg_of_pos (weight_nonneg S) zero_lt_one)).mp small
  have ht := mul_nonneg ep.le (weight_nonneg T)
  rw [bump_payment,bump_payment]
  linarith only [pr,ep,ht]

theorem pricing (v : A → G → ℝ) (nn : Nonnegative v) :
    ∃ w : A → G → ℝ, Positive w ∧ Generic w ∧ Preserves v w := by
  obtain ⟨ε,ep,h⟩ := one_scale v
  refine ⟨bump v ε,fun i g => add_pos_of_nonneg_of_pos (nn i g) (mul_pos ep (positive_binary g)),?_,h⟩
  intro i S T eq
  rcases lt_trichotomy (payment v i S) (payment v i T) with l|old|r
  · exact (ne_of_lt (h i S T l) eq).elim
  · rw [bump_payment,bump_payment,old] at eq
    exact weight_injective (mul_left_cancel₀ (ne_of_gt ep) (add_left_cancel eq))
  · exact (ne_of_lt (h i T S r) eq.symm).elim

def packet (X : G → A) (j : A) : Finset G := univ.filter (fun g => X g = j)
def Fair (v : A → G → ℝ) (X : G → A) : Prop :=
  ∀ i j : A, i ≠ j → ∀ g ∈ packet X j, payment v i ((packet X j).erase g) ≤ payment v i (packet X i)
def fairMaps (v : A → G → ℝ) : Finset (G → A) := by classical exact univ.filter (Fair v)
def count (v : A → G → ℝ) := (fairMaps v).card
theorem inclusion (v w : A → G → ℝ) (p : Preserves v w) : fairMaps w ⊆ fairMaps v := by
  classical
  intro X hx
  have good : Fair w X := (mem_filter.mp hx).2
  apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
  intro i j ij g hg
  by_contra no
  exact (not_lt_of_ge (good i j ij g hg)) (p i _ _ (lt_of_not_ge no))

theorem threshold_iff (q : Nat) :
    (∀ v : A → G → ℝ, Nonnegative v → q ≤ count v) ↔
    (∀ v : A → G → ℝ, Positive v → Generic v → q ≤ count v) := by
  constructor
  · intro h v nn _;exact h v (fun i g => (nn i g).le)
  · intro h v nn
    obtain ⟨w,p,g,inc⟩ := pricing v nn
    exact (h w p g).trans (card_le_card (inclusion v w inc))

def allCounts (A G : Type) [Fintype A] [Fintype G] [DecidableEq A] [DecidableEq G] : Set Nat :=
  {z | ∃ v : A → G → ℝ, Nonnegative v ∧ count v = z}
def genericCounts (A G : Type) [Fintype A] [Fintype G] [DecidableEq A] [DecidableEq G] : Set Nat :=
  {z | ∃ v : A → G → ℝ, Positive v ∧ Generic v ∧ count v = z}
theorem least_iff (q : Nat) : IsLeast (allCounts A G) q ↔ IsLeast (genericCounts A G) q := by
  have sub : genericCounts A G ⊆ allCounts A G := by
    rintro t ⟨v,pos,_,e⟩; exact ⟨v,(fun i g => (pos i g).le),e⟩
  have dom (t : Nat) (h : t ∈ allCounts A G) : ∃ d ∈ genericCounts A G, d ≤ t := by
    obtain ⟨v,nn,rfl⟩ := h
    obtain ⟨w,pos,gen,inc⟩ := pricing v nn
    exact ⟨_,⟨w,pos,gen,rfl⟩,card_le_card (inclusion v w inc)⟩
  constructor
  · intro a
    obtain ⟨d,m,lo⟩ := dom q a.1
    have eq := le_antisymm lo (a.2 (sub m))
    exact ⟨eq ▸ m,fun _ m => a.2 (sub m)⟩
  · intro a
    refine ⟨sub a.1,?_⟩
    intro t m;obtain ⟨d,m,lo⟩ := dom t m
    exact (a.2 m).trans lo

theorem both_attained : (∃ q, q ∈ allCounts A G) ∧ (∃ q, q ∈ genericCounts A G) := by
  let v : A → G → ℝ := fun _ _ => 0
  have nn : Nonnegative v := fun _ _ => le_rfl
  obtain ⟨w,p,g,_⟩ := pricing v nn
  exact ⟨⟨_,v,nn,rfl⟩,⟨_,w,p,g,rfl⟩⟩

def fullMinimum (A G : Type) [Fintype A] [Fintype G] [DecidableEq A] [DecidableEq G] : Nat := by
  classical exact Nat.find (both_attained (A:=A) (G:=G)).1
def genericMinimum (A G : Type) [Fintype A] [Fintype G] [DecidableEq A] [DecidableEq G] : Nat := by
  classical exact Nat.find (both_attained (A:=A) (G:=G)).2
theorem minimum_eq : fullMinimum A G = genericMinimum A G := by
  classical
  have F : IsLeast (allCounts A G) (fullMinimum A G) :=
    ⟨Nat.find_spec _,fun _ he => Nat.find_min' _ he⟩
  have W : IsLeast (genericCounts A G) (genericMinimum A G) :=
    ⟨Nat.find_spec _,fun _ he => Nat.find_min' _ he⟩
  have same := (least_iff (A:=A) (G:=G) _).mp F
  exact le_antisymm (same.2 W.1) (W.2 same.1)
end
end ValuationTools.FiniteRepricing
