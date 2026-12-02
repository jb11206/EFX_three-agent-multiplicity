import MinimumMultiplicity.ValuationTools.AllRungsUpper

namespace ValuationTools.SharpFamily
open Finset ValuationTools.TwoCuts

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

def label {k : Nat} : Goods k ↪ Nat where
  toFun
    | Sum.inl g => g.val
    | Sum.inr g => 4 + g.val
  inj' := by
    intro a b e
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Fin.ext e)
      | inr b => change a.val = 4 + b.val at e;omega
    | inr a =>
      cases b with
      | inl b => change 4 + a.val = b.val at e;omega
      | inr b => exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel e))

def noise {k : Nat} (S : Finset (Goods k)) : Nat := ∑ g ∈ S, 2 ^ label g
def scale (k : Nat) := 2 ^ (4+k)
theorem bounded_label {k : Nat} (g : Goods k) : label g < 4+k := by
  cases g with
  | inl g => change g.val < 4+k;omega
  | inr g => change 4+g.val < 4+k;omega
private theorem mapBound {k : Nat} (S : Finset (Goods k)) : ∀ x ∈ S.map label, x < 4+k := by
  rintro x hx;obtain ⟨g,_,rfl⟩ := Finset.mem_map.mp hx;exact bounded_label g
theorem noise_lt {k : Nat} (S : Finset (Goods k)) : noise S < scale k := by
  simpa only [Finset.sum_map,noise,scale] using binary_sum_lt_power (4+k) (S.map label) (mapBound S)
theorem noise_injective {k : Nat} : Function.Injective (@noise k) := by
  intro S T eq
  apply Finset.map_injective label
  apply bounded_binary_sum_injective (4+k) _ _ (mapBound S) (mapBound T)
  simpa only [Finset.sum_map,noise] using eq

def baseSum {k : Nat} (f : Goods k → Nat) (S : Finset (Goods k)) : Nat := ∑ g ∈ S, f g
def bump {k : Nat} (f : Goods k → Nat) (g : Goods k) := f g * scale k + 2 ^ label g
theorem bsum {k : Nat} (f : Goods k → Nat) (S : Finset (Goods k)) :
    baseSum (bump f) S = baseSum f S * scale k + noise S := by
  simp [baseSum,bump,noise,Finset.sum_add_distrib,Finset.sum_mul]
theorem strict_bump {k : Nat} (f : Goods k → Nat) {S T : Finset (Goods k)} (lt : baseSum f S < baseSum f T) :
    baseSum (bump f) S < baseSum (bump f) T := by
  rw [bsum,bsum]
  have n := noise_lt S
  have le := Nat.mul_le_mul_right (scale k) lt
  rw [Nat.succ_mul] at le
  omega
theorem bump_inj {k : Nat} (f : Goods k → Nat) : Function.Injective (baseSum (bump f)) := by
  intro S T eq
  rcases lt_trichotomy (baseSum f S) (baseSum f T) with l|v|r
  · exact (ne_of_lt (strict_bump f l) eq).elim
  · rw [bsum,bsum,v] at eq
    exact noise_injective (Nat.add_left_cancel eq)
  · exact (ne_of_lt (strict_bump f r) eq.symm).elim
def sharpPositive (k : Nat) (i : I) (g : Goods k) : ℝ := bump (natPrice k i) g
theorem pos_atoms {k : Nat} (i : I) (g : Goods k) : 0 < sharpPositive k i g := by
  change (0:ℝ) < ((natPrice k i g * scale k + 2 ^ label g : Nat):ℝ)
  exact_mod_cast (show 0 < natPrice k i g * scale k + 2 ^ label g from
    Nat.add_pos_right _ (Nat.pow_pos (by decide : 0 < (2:Nat))))
private theorem rc {k : Nat} (f : Goods k → Nat) (S : Finset (Goods k)) :
    TwoCuts.val (fun g => (f g : ℝ)) S = (baseSum f S : ℝ) := by simp [TwoCuts.val,baseSum]
theorem subset_generic {k : Nat} (i : I) : Function.Injective (TwoCuts.val (sharpPositive k i)) := by
  intro S T h
  change TwoCuts.val (fun g => (bump (natPrice k i) g : ℝ)) S =
    TwoCuts.val (fun g => (bump (natPrice k i) g : ℝ)) T at h
  rw [rc,rc] at h
  exact bump_inj _ (by exact_mod_cast h)
theorem preserved {k : Nat} (i : I) {S T : Finset (Goods k)}
    (h : TwoCuts.val (realPrice k i) S < TwoCuts.val (realPrice k i) T) :
    TwoCuts.val (sharpPositive k i) S < TwoCuts.val (sharpPositive k i) T := by
  change TwoCuts.val (fun g => (natPrice k i g : ℝ)) S < TwoCuts.val (fun g => (natPrice k i g : ℝ)) T at h
  change TwoCuts.val (fun g => (bump (natPrice k i) g : ℝ)) S < TwoCuts.val (fun g => (bump (natPrice k i) g : ℝ)) T
  rw [rc,rc] at h ⊢
  exact_mod_cast (strict_bump (natPrice k i) (S:=S) (T:=T) (by exact_mod_cast h))
theorem positive_iff {k : Nat} (X : Goods k → I) :
    physicalEFX (sharpPositive k) X ↔ physicalEFX (realPrice k) X := by
  constructor
  · intro hp i j ij g hg
    by_contra h;exact (not_lt_of_ge (hp i j ij g hg)) (preserved i (lt_of_not_ge h))
  · intro h
    rw [shape X h]
    intro i j ij g hg
    have cmp := preserved i (all_strict_envy_free (k:=k) (X (Sum.inl 3)) i j ij)
    have val := val_erase (w:=sharpPositive k i) hg
    linarith [pos_atoms i g]

noncomputable def goodPositive (k : Nat) : Finset (Goods k → I) := by
  classical exact Finset.univ.filter (physicalEFX (sharpPositive k))
theorem positive_exact_three (k : Nat) : (goodPositive k).card = 3 := by
  classical
  have eq : goodPositive k = fairMaps k := by ext X;simpa [goodPositive,fairMaps] using positive_iff X
  rw [eq];exact exact_three k
end ValuationTools.SharpFamily
