import MinimumMultiplicity.ValuationTools.StableMinimum
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ext
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace AllocationTheory.AllInventory
variable {k : Nat}

abbrev Agent := Fin 3

def val (w : (Fin (k+3)) → ℝ) (S : Finset (Fin (k+3))) : ℝ := ∑ g ∈ S, w g

def PartitionOn {n : ℕ} (S : Finset (Fin (k+3))) (X : Fin n → Finset (Fin (k+3))) : Prop :=
  (∀ i, X i ⊆ S) ∧ ∀ g ∈ S, ∃! i, g ∈ X i

def Full {n : ℕ} (X : Fin n → Finset (Fin (k+3))) : Prop :=
  PartitionOn Finset.univ X

def EFX (v : (Agent → Fin (k+3) → ℝ)) (X : (Agent → Finset (Fin (k+3)))) : Prop :=
  ∀ i j g, g ∈ X j → val (v i) ((X j).erase g) ≤ val (v i) (X i)

def HasEFX (v : (Agent → Fin (k+3) → ℝ)) : Prop := ∃ X, Full X ∧ EFX v X

def Accepts (v : (Agent → Fin (k+3) → ℝ)) (i : Agent) (X : (Agent → Finset (Fin (k+3)))) (p : Agent) : Prop :=
  ∀ q g, g ∈ X q → val (v i) ((X q).erase g) ≤ val (v i) (X p)

def Positive (v : (Agent → Fin (k+3) → ℝ)) : Prop := ∀ i g, 0 < v i g

def DistinctRow (w : (Fin (k+3)) → ℝ) : Prop := Function.Injective (val w)

@[simp] theorem val_empty (w : (Fin (k+3)) → ℝ) : val w ∅ = 0 := by simp [val]

theorem val_nonneg (w : (Fin (k+3)) → ℝ) (hn : ∀ g, 0 ≤ w g) (S : Finset (Fin (k+3))) :
    0 ≤ val w S := by
  exact Finset.sum_nonneg (fun g _ => hn g)

theorem val_insert (w : (Fin (k+3)) → ℝ) (g : (Fin (k+3))) (S : Finset (Fin (k+3))) (hg : g ∉ S) :
    val w (insert g S) = w g + val w S := by simp [val, hg]

theorem val_erase (w : (Fin (k+3)) → ℝ) (g : (Fin (k+3))) (S : Finset (Fin (k+3))) (hg : g ∈ S) :
    val w S = w g + val w (S.erase g) := by
  calc
    val w S = val w (insert g (S.erase g)) := by rw [Finset.insert_erase hg]
    _ = w g + val w (S.erase g) := val_insert w g (S.erase g) (by simp)

theorem val_erase_le (w : (Fin (k+3)) → ℝ) (hn : ∀ g, 0 ≤ w g)
    (g : (Fin (k+3))) (S : Finset (Fin (k+3))) (hg : g ∈ S) :
    val w (S.erase g) ≤ val w S := by
  have he := val_erase w g S hg
  have hp := hn g
  linarith

theorem val_mono (w : (Fin (k+3)) → ℝ) (hn : ∀ g, 0 ≤ w g)
    {S T : Finset (Fin (k+3))} (h : S ⊆ T) : val w S ≤ val w T := by
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun g _ _ => hn g)

theorem val_union (w : (Fin (k+3)) → ℝ) (S T : Finset (Fin (k+3))) (h : Disjoint S T) :
    val w (S ∪ T) = val w S + val w T := by
  exact Finset.sum_union h

theorem full_owner_unique (X : (Agent → Finset (Fin (k+3)))) (h : Full X)
    {g : (Fin (k+3))} {i j : Agent} (hi : g ∈ X i) (hj : g ∈ X j) : i = j := by
  obtain ⟨k, _, hk⟩ := h.2 g (Finset.mem_univ g)
  exact (hk i hi).trans (hk j hj).symm

theorem full_disjoint (X : (Agent → Finset (Fin (k+3)))) (h : Full X)
    {i j : Agent} (hij : i ≠ j) : Disjoint (X i) (X j) := by
  apply Finset.disjoint_left.mpr
  intro g hi hj
  exact hij (full_owner_unique X h hi hj)

theorem favorite_accepts (v : (Agent → Fin (k+3) → ℝ)) (hn : ∀ i g, 0 ≤ v i g)
    (i : Agent) (X : (Agent → Finset (Fin (k+3)))) (p : Agent)
    (h : ∀ q, val (v i) (X q) ≤ val (v i) (X p)) : Accepts v i X p := by
  intro q g hg
  exact (val_erase_le (v i) (hn i) g (X q) hg).trans (h q)

theorem exists_accepts (v : (Agent → Fin (k+3) → ℝ)) (hn : ∀ i g, 0 ≤ v i g)
    (i : Agent) (X : (Agent → Finset (Fin (k+3)))) : ∃ p, Accepts v i X p := by
  classical
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image (Finset.univ : Finset Agent)
    (fun q => val (v i) (X q)) (by simp)
  exact ⟨p, favorite_accepts v hn i X p (fun q => hp q (Finset.mem_univ q))⟩

end AllocationTheory.AllInventory

namespace AllocationTheory.AllInventory
variable {k : Nat}

def movePacket {n : ℕ} (X : Fin n → Finset (Fin (k+3)))
    (i j : Fin n) (g : (Fin (k+3))) : Fin n → Finset (Fin (k+3)) :=
  fun a => if a = i then insert g (X a)
    else if a = j then (X a).erase g else X a

theorem partition_owner_unique {n : ℕ} (S : Finset (Fin (k+3)))
    (X : Fin n → Finset (Fin (k+3))) (hX : PartitionOn S X)
    {g : (Fin (k+3))} {i j : Fin n} (hi : g ∈ X i) (hj : g ∈ X j) : i = j := by
  obtain ⟨a, _, ha⟩ := hX.2 g (hX.1 i hi)
  exact (ha i hi).trans (ha j hj).symm

theorem movePacket_partition {n : ℕ} (S : Finset (Fin (k+3)))
    (X : Fin n → Finset (Fin (k+3))) (hX : PartitionOn S X)
    (i j : Fin n) (hij : i ≠ j) (g : (Fin (k+3))) (hg : g ∈ X j) :
    PartitionOn S (movePacket X i j g) := by
  classical
  have hgS : g ∈ S := hX.1 j hg
  have hother (a : Fin n) (t : (Fin (k+3))) (htg : t ≠ g) :
      t ∈ movePacket X i j g a ↔ t ∈ X a := by
    by_cases hai : a = i
    · simp [movePacket, hai, htg]
    · by_cases haj : a = j
      · simp [movePacket, haj, Ne.symm hij, htg]
      · simp [movePacket, hai, haj]
  have hgood (a : Fin n) : g ∈ movePacket X i j g a ↔ a = i := by
    by_cases hai : a = i
    · simp [movePacket, hai]
    · by_cases haj : a = j
      · simp [movePacket, haj, Ne.symm hij]
      · have hga : g ∉ X a := by
          intro h
          exact haj (partition_owner_unique S X hX h hg)
        simp [movePacket, hai, haj, hga]
  constructor
  · intro a t ht
    by_cases htg : t = g
    · simpa [htg] using hgS
    · exact hX.1 a ((hother a t htg).mp ht)
  · intro t htS
    by_cases htg : t = g
    · subst t
      exact ⟨i, (hgood i).mpr rfl, fun a ha => (hgood a).mp ha⟩
    · obtain ⟨a, ha, hu⟩ := hX.2 t htS
      exact ⟨a, (hother a t htg).mpr ha,
        fun b hb => hu b ((hother b t htg).mp hb)⟩

def squareEnergy {n : ℕ} (w : (Fin (k+3)) → ℝ) (X : Fin n → Finset (Fin (k+3))) : ℝ :=
  ∑ i, (val w (X i)) ^ 2

theorem sum_squares_two_change {n : ℕ}
    (f f' : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j)
    (a b : ℝ) (hi : f' i = a) (hj : f' j = b)
    (hrest : ∀ t, t ≠ i → t ≠ j → f' t = f t) :
    (∑ t, (f' t) ^ 2) = (∑ t, (f t) ^ 2) +
      (a ^ 2 - (f i) ^ 2) + (b ^ 2 - (f j) ^ 2) := by
  classical
  have hp (t : Fin n) :
      (f' t) ^ 2 = (f t) ^ 2 +
        (if t = i then a ^ 2 - (f i) ^ 2 else 0) +
        (if t = j then b ^ 2 - (f j) ^ 2 else 0) := by
    by_cases hti : t = i
    · subst t
      simp [hi, hij] <;> ring
    · by_cases htj : t = j
      · subst t
        simp [hj, Ne.symm hij] <;> ring
      · rw [hrest t hti htj]
        simp [hti, htj]
  calc
    (∑ t, (f' t) ^ 2) = ∑ t, ((f t) ^ 2 +
      (if t = i then a ^ 2 - (f i) ^ 2 else 0) +
      (if t = j then b ^ 2 - (f j) ^ 2 else 0)) := by
        exact Finset.sum_congr rfl (fun t _ => hp t)
    _ = _ := by simp [Finset.sum_add_distrib]

theorem balanced_partition_floor {n : ℕ} (_hn : 0 < n)
    (w : (Fin (k+3)) → ℝ) (hpos : ∀ g, 0 < w g)
    (S : Finset (Fin (k+3))) (X : Fin n → Finset (Fin (k+3)))
    (hX : PartitionOn S X) (b : ℝ)
    (hfloor : ∀ i, b ≤ val w (X i)) :
    ∃ Y : Fin n → Finset (Fin (k+3)),
      PartitionOn S Y ∧ (∀ i, b ≤ val w (Y i)) ∧
      ∀ i j g, g ∈ Y j → val w ((Y j).erase g) ≤ val w (Y i) := by
  classical
  let feasible : Finset (Fin n → Finset (Fin (k+3))) := Finset.univ.filter
    (fun Z => PartitionOn S Z ∧ ∀ i, b ≤ val w (Z i))
  have hXmem : X ∈ feasible := by
    simp only [feasible, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hX, hfloor⟩
  obtain ⟨Y, hYmem, hmin⟩ :=
    Finset.exists_min_image feasible (squareEnergy w) ⟨X, hXmem⟩
  have hYdata : PartitionOn S Y ∧ ∀ i, b ≤ val w (Y i) :=
    (Finset.mem_filter.mp hYmem).2
  obtain ⟨hY, hYfloor⟩ := hYdata
  refine ⟨Y, hY, hYfloor, ?_⟩
  intro i j g hg
  by_contra hbad
  have hlt : val w (Y i) < val w ((Y j).erase g) := lt_of_not_ge hbad
  have hgpos := hpos g
  have herase := val_erase w g (Y j) hg
  have hij : i ≠ j := by
    intro h
    subst j
    linarith
  have hgi : g ∉ Y i := by
    intro h
    exact hij (partition_owner_unique S Y hY h hg)
  let Z := movePacket Y i j g
  have hZi : val w (Z i) = val w (Y i) + w g := by
    simpa [Z, movePacket, add_comm] using val_insert w g (Y i) hgi
  have hZjSet : Z j = (Y j).erase g := by
    simp [Z, movePacket, Ne.symm hij]
  have hZj : val w (Z j) = val w (Y j) - w g := by
    rw [hZjSet]
    linarith
  have hZrest : ∀ t, t ≠ i → t ≠ j → val w (Z t) = val w (Y t) := by
    intro t hti htj
    simp [Z, movePacket, hti, htj]
  have hZfloor : ∀ t, b ≤ val w (Z t) := by
    intro t
    by_cases hti : t = i
    · subst t
      rw [hZi]
      linarith [hYfloor i]
    · by_cases htj : t = j
      · subst t
        rw [hZjSet]
        exact (hYfloor i).trans hlt.le
      · rw [hZrest t hti htj]
        exact hYfloor t
  have hZmem : Z ∈ feasible := by
    simp only [feasible, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨movePacket_partition S Y hY i j hij g hg, hZfloor⟩
  have henergy : squareEnergy w Z = squareEnergy w Y +
      ((val w (Y i) + w g) ^ 2 - (val w (Y i)) ^ 2) +
      ((val w (Y j) - w g) ^ 2 - (val w (Y j)) ^ 2) :=
    sum_squares_two_change (fun t => val w (Y t)) (fun t => val w (Z t))
      i j hij (val w (Y i) + w g) (val w (Y j) - w g) hZi hZj hZrest
  have hgap : 0 < val w (Y j) - val w (Y i) - w g := by linarith
  have hproduct : 0 < w g * (val w (Y j) - val w (Y i) - w g) :=
    mul_pos hgpos hgap
  have hdecrease : squareEnergy w Z < squareEnergy w Y := by
    nlinarith [henergy, hproduct]
  exact (not_lt_of_ge (hmin Z hZmem)) hdecrease

end AllocationTheory.AllInventory

namespace AllocationTheory.AllInventory
variable {k : Nat}

theorem minimal_paying_subset
    (w : (Fin (k+3)) → ℝ) (_hn : ∀ g, 0 ≤ w g)
    (S : Finset (Fin (k+3))) (b : ℝ) (hpay : b < val w S) :
    ∃ P : Finset (Fin (k+3)), P ⊆ S ∧ b < val w P ∧
      ∀ g ∈ P, val w (P.erase g) ≤ b := by
  classical
  let F : Finset (Finset (Fin (k+3))) := S.powerset.filter (fun P => b < val w P)
  have hF : F.Nonempty := ⟨S, by simp [F, hpay]⟩
  obtain ⟨P, hP, hmin⟩ := Finset.exists_min_image F Finset.card hF
  have hPS : P ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1
  have hbP : b < val w P := (Finset.mem_filter.mp hP).2
  refine ⟨P, hPS, hbP, ?_⟩
  intro g hg
  by_contra hbad
  have hcrop : P.erase g ∈ F := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, lt_of_not_ge hbad⟩
    exact (Finset.erase_subset g P).trans hPS
  have hcard := hmin (P.erase g) hcrop
  have hlt := Finset.card_lt_card (Finset.erase_ssubset hg)
  omega

end AllocationTheory.AllInventory

namespace AllocationTheory.AllInventory
variable {k : Nat}

theorem val_pos (w : (Fin (k+3)) → ℝ) (hp : ∀ g, 0 < w g)
    (S : Finset (Fin (k+3))) (hS : S.Nonempty) : 0 < val w S := by
  exact Finset.sum_pos (fun g _ => hp g) hS

theorem full_cover (X : (Agent → Finset (Fin (k+3)))) (hX : Full X) (g : (Fin (k+3))) :
    g ∈ X 0 ∨ g ∈ X 1 ∨ g ∈ X 2 := by
  obtain ⟨i, hi, _⟩ := hX.2 g (Finset.mem_univ g)
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr hi)

theorem full_three (P Q R : Finset (Fin (k+3)))
    (hPQ : Disjoint P Q) (hPR : Disjoint P R) (hQR : Disjoint Q R)
    (hcover : ∀ g, g ∈ P ∨ g ∈ Q ∨ g ∈ R) :
    Full (![P, Q, R] : (Agent → Finset (Fin (k+3)))) := by
  refine ⟨fun i => Finset.subset_univ _, ?_⟩
  intro g _
  rcases hcover g with hp | hq | hr
  · refine ⟨0, hp, ?_⟩
    intro i hi
    fin_cases i
    · rfl
    · exact False.elim (Finset.disjoint_left.mp hPQ hp hi)
    · exact False.elim (Finset.disjoint_left.mp hPR hp hi)
  · refine ⟨1, hq, ?_⟩
    intro i hi
    fin_cases i
    · exact False.elim (Finset.disjoint_left.mp hPQ hi hq)
    · rfl
    · exact False.elim (Finset.disjoint_left.mp hQR hq hi)
  · refine ⟨2, hr, ?_⟩
    intro i hi
    fin_cases i
    · exact False.elim (Finset.disjoint_left.mp hPR hi hr)
    · exact False.elim (Finset.disjoint_left.mp hQR hi hr)
    · rfl

theorem partition_two (P Q S : Finset (Fin (k+3)))
    (hd : Disjoint P Q) (hu : P ∪ Q = S) :
    PartitionOn S (![P,Q] : Fin 2 → Finset (Fin (k+3))) := by
  constructor
  · intro i g hg
    rw [← hu]
    fin_cases i
    · exact Finset.mem_union.mpr (Or.inl hg)
    · exact Finset.mem_union.mpr (Or.inr hg)
  · intro g hg
    rw [← hu] at hg
    rcases Finset.mem_union.mp hg with hp | hq
    · refine ⟨0, hp, ?_⟩
      intro i hi
      fin_cases i
      · rfl
      · exact False.elim (Finset.disjoint_left.mp hd hp hi)
    · refine ⟨1, hq, ?_⟩
      intro i hi
      fin_cases i
      · exact False.elim (Finset.disjoint_left.mp hd hi hq)
      · rfl

theorem partition_two_union (S : Finset (Fin (k+3))) (U : Fin 2 → Finset (Fin (k+3)))
    (hU : PartitionOn S U) : U 0 ∪ U 1 = S := by
  ext g
  constructor
  · intro hg
    rcases Finset.mem_union.mp hg with h0 | h1
    · exact hU.1 0 h0
    · exact hU.1 1 h1
  · intro hg
    obtain ⟨i, hi, _⟩ := hU.2 g hg
    fin_cases i
    · exact Finset.mem_union.mpr (Or.inl hi)
    · exact Finset.mem_union.mpr (Or.inr hi)

theorem partition_two_disjoint (S : Finset (Fin (k+3))) (U : Fin 2 → Finset (Fin (k+3)))
    (hU : PartitionOn S U) : Disjoint (U 0) (U 1) := by
  apply Finset.disjoint_left.mpr
  intro g h0 h1
  have h := partition_owner_unique S U hU h0 h1
  norm_num at h

theorem full_from_pool (X : (Agent → Finset (Fin (k+3)))) (hX : Full X)
    (U : Fin 2 → Finset (Fin (k+3))) (hU : PartitionOn (X 0 ∪ X 2) U) :
    Full (![U 0, X 1, U 1] : (Agent → Finset (Fin (k+3)))) := by
  have h01 := full_disjoint X hX (i := 0) (j := 1) (by decide)
  have h21 := full_disjoint X hX (i := 2) (j := 1) (by decide)
  have havoid (i : Fin 2) : Disjoint (U i) (X 1) := by
    apply Finset.disjoint_left.mpr
    intro g hu h1
    rcases Finset.mem_union.mp (hU.1 i hu) with h0 | h2
    · exact Finset.disjoint_left.mp h01 h0 h1
    · exact Finset.disjoint_left.mp h21 h2 h1
  apply full_three (U 0) (X 1) (U 1) (havoid 0)
    (partition_two_disjoint _ U hU) (havoid 1).symm
  intro g
  by_cases h1 : g ∈ X 1
  · exact Or.inr (Or.inl h1)
  · have hp : g ∈ X 0 ∪ X 2 := by
      rcases full_cover X hX g with h0 | hx | h2
      · exact Finset.mem_union.mpr (Or.inl h0)
      · exact False.elim (h1 hx)
      · exact Finset.mem_union.mpr (Or.inr h2)
    rw [← partition_two_union _ U hU] at hp
    rcases Finset.mem_union.mp hp with h0 | h2
    · exact Or.inl h0
    · exact Or.inr (Or.inr h2)

theorem trim_pool_full (X : (Agent → Finset (Fin (k+3)))) (hX : Full X)
    (P : Finset (Fin (k+3))) (hP : P ⊆ X 0 ∪ X 2) :
    Full (![P, X 1, (X 0 ∪ X 2) \ P] : (Agent → Finset (Fin (k+3)))) := by
  have hd : Disjoint P ((X 0 ∪ X 2) \ P) := by
    apply Finset.disjoint_left.mpr
    intro g hp hr
    exact (Finset.mem_sdiff.mp hr).2 hp
  have hu : P ∪ ((X 0 ∪ X 2) \ P) = X 0 ∪ X 2 := by
    ext g
    by_cases hg : g ∈ P
    · simp [hg, hP hg]
    · simp [hg]
  exact full_from_pool X hX ![P, (X 0 ∪ X 2) \ P]
    (partition_two P _ _ hd hu)

theorem head_mono (w : (Fin (k+3)) → ℝ) (hn : ∀ g, 0 ≤ w g)
    {P D : Finset (Fin (k+3))} (h : P ⊆ D) (g : (Fin (k+3))) :
    val w (P.erase g) ≤ val w (D.erase g) := by
  apply val_mono w hn
  intro t ht
  obtain ⟨htg, htP⟩ := Finset.mem_erase.mp ht
  exact Finset.mem_erase.mpr ⟨htg, h htP⟩

def reorder (X : (Agent → Finset (Fin (k+3)))) (p : Equiv.Perm Agent) : (Agent → Finset (Fin (k+3))) := fun i => X (p i)

theorem partition_reorder {n : ℕ} (S : Finset (Fin (k+3)))
    (X : Fin n → Finset (Fin (k+3))) (hX : PartitionOn S X) (p : Equiv.Perm (Fin n)) :
    PartitionOn S (fun i => X (p i)) := by
  refine ⟨fun i => hX.1 (p i), ?_⟩
  intro g hg
  obtain ⟨i,hi,hu⟩ := hX.2 g hg
  refine ⟨p.symm i, ?_, ?_⟩
  · simpa using hi
  · intro j hj
    have h := hu (p j) hj
    simpa using congrArg p.symm h

theorem full_reorder (X : (Agent → Finset (Fin (k+3)))) (hX : Full X) (p : Equiv.Perm Agent) :
    Full (reorder X p) := by
  refine ⟨fun i => Finset.subset_univ _, ?_⟩
  intro g _
  obtain ⟨i, hi, hu⟩ := hX.2 g (Finset.mem_univ g)
  refine ⟨p.symm i, ?_, ?_⟩
  · simpa [reorder] using hi
  · intro j hj
    have h := hu (p j) hj
    simpa using congrArg p.symm h

theorem accepts_reorder (v : (Agent → Fin (k+3) → ℝ)) (i : Agent) (X : (Agent → Finset (Fin (k+3))))
    (p : Equiv.Perm Agent) (j : Agent) :
    Accepts v i (reorder X p) j ↔ Accepts v i X (p j) := by
  constructor
  · intro h q g hg
    have hmem : g ∈ reorder X p (p.symm q) := by simpa [reorder] using hg
    simpa [reorder] using h (p.symm q) g hmem
  · intro h q g hg
    exact h (p q) g hg

theorem hasEFX_of_matching (v : (Agent → Fin (k+3) → ℝ)) (X : (Agent → Finset (Fin (k+3)))) (hX : Full X)
    (p : Equiv.Perm Agent) (h : ∀ i, Accepts v i X (p i)) : HasEFX v := by
  refine ⟨reorder X p, full_reorder X hX p, ?_⟩
  intro i j g hg
  exact h i (p j) g hg

def MatchingPattern (R : Agent → Agent → Prop) : Prop :=
  (R 0 0 ∧ R 1 1 ∧ R 2 2) ∨ (R 0 0 ∧ R 1 2 ∧ R 2 1) ∨
  (R 0 1 ∧ R 1 0 ∧ R 2 2) ∨ (R 0 1 ∧ R 1 2 ∧ R 2 0)

theorem matchingPattern_hasEFX (v : (Agent → Fin (k+3) → ℝ)) (X : (Agent → Finset (Fin (k+3)))) (hX : Full X)
    (h : MatchingPattern (fun i p => Accepts v i X p)) : HasEFX v := by
  rcases h with ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩
  · apply hasEFX_of_matching v X hX (Equiv.ofBijective ![0,1,2] (by decide))
    intro i
    fin_cases i <;> assumption
  · apply hasEFX_of_matching v X hX (Equiv.ofBijective ![0,2,1] (by decide))
    intro i
    fin_cases i <;> assumption
  · apply hasEFX_of_matching v X hX (Equiv.ofBijective ![1,0,2] (by decide))
    intro i
    fin_cases i <;> assumption
  · apply hasEFX_of_matching v X hX (Equiv.ofBijective ![1,2,0] (by decide))
    intro i
    fin_cases i <;> assumption

theorem failed_matching_pattern (R : Agent → Agent → Prop)
    (h00 : R 0 0) (h01 : R 0 1) (hz : R 1 2 ∨ R 2 2)
    (h1 : ∃ p, R 1 p) (h2 : ∃ p, R 2 p) (hn : ¬ MatchingPattern R) :
    (R 1 2 ∧ ¬ R 1 0 ∧ ¬ R 1 1) ∧ (R 2 2 ∧ ¬ R 2 0 ∧ ¬ R 2 1) := by
  have h1' : R 1 0 ∨ R 1 1 ∨ R 1 2 := by
    obtain ⟨p,hp⟩ := h1
    fin_cases p <;> tauto
  have h2' : R 2 0 ∨ R 2 1 ∨ R 2 2 := by
    obtain ⟨p,hp⟩ := h2
    fin_cases p <;> tauto
  unfold MatchingPattern at hn
  tauto

theorem accepts_after_trim (v : (Agent → Fin (k+3) → ℝ)) (hn : ∀ i g, 0 ≤ v i g)
    (i : Agent) (D Q E P R : Finset (Fin (k+3)))
    (hPD : P ⊆ D) (hER : E ⊆ R)
    (hacc : Accepts v i ![D,Q,E] 2) : Accepts v i ![P,Q,R] 2 := by
  intro q g hg
  have hgrow := val_mono (v i) (hn i) hER
  fin_cases q
  · exact (head_mono (v i) (hn i) hPD g).trans ((hacc 0 g (hPD hg)).trans hgrow)
  · exact (hacc 1 g hg).trans hgrow
  · exact val_erase_le (v i) (hn i) g R hg

def Admissible (v : (Agent → Fin (k+3) → ℝ)) (X : (Agent → Finset (Fin (k+3)))) : Prop :=
  Full X ∧ Accepts v 0 X 0 ∧ Accepts v 0 X 1 ∧
    (Accepts v 1 X 2 ∨ Accepts v 2 X 2)

def potential (v : (Agent → Fin (k+3) → ℝ)) (X : (Agent → Finset (Fin (k+3)))) : ℝ :=
  min (val (v 0) (X 0)) (val (v 0) (X 1))

theorem rebalance_above (v : (Agent → Fin (k+3) → ℝ)) (hp : Positive v)
    (X : (Agent → Finset (Fin (k+3)))) (hX : Full X) (x : ℝ)
    (hfloor : ∀ i, x < val (v 0) (X i)) :
    ∃ Y, Admissible v Y ∧ x < potential v Y := by
  classical
  let b := min (val (v 0) (X 0)) (min (val (v 0) (X 1)) (val (v 0) (X 2)))
  have hb : x < b := lt_min (hfloor 0) (lt_min (hfloor 1) (hfloor 2))
  have hbfloor : ∀ i, b ≤ val (v 0) (X i) := by
    intro i
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Z,hZ,hZfloor,hZefx⟩ := balanced_partition_floor (by decide)
    (v 0) (hp 0) Finset.univ X hX b hbfloor
  have hn : ∀ i g, 0 ≤ v i g := fun i g => (hp i g).le
  obtain ⟨p,hpacc⟩ := exists_accepts v hn 1 Z
  let s : Equiv.Perm Agent := Equiv.swap 2 p
  let Y := reorder Z s
  have hYfloor : ∀ i, x < val (v 0) (Y i) := by
    intro i
    exact hb.trans_le (hZfloor (s i))
  have hA : ∀ i, Accepts v 0 Y i := by
    intro i
    apply (accepts_reorder v 0 Z s i).mpr
    exact hZefx (s i)
  have hB : Accepts v 1 Y 2 := by
    apply (accepts_reorder v 1 Z s 2).mpr
    simpa [s] using hpacc
  exact ⟨Y, ⟨full_reorder Z hZ s, hA 0, hA 1, Or.inl hB⟩,
    lt_min (hYfloor 0) (hYfloor 1)⟩

theorem repair_above (v : (Agent → Fin (k+3) → ℝ)) (hp : Positive v)
    (P Q R : Finset (Fin (k+3))) (hfull : Full (![P,Q,R] : (Agent → Finset (Fin (k+3)))))
    (x : ℝ) (hP : x < val (v 0) P) (hQ : x < val (v 0) Q)
    (hPQ : ∀ g ∈ Q, val (v 0) (Q.erase g) ≤ val (v 0) P)
    (hQP : ∀ g ∈ P, val (v 0) (P.erase g) ≤ val (v 0) Q)
    (hR : Accepts v 1 ![P,Q,R] 2 ∨ Accepts v 2 ![P,Q,R] 2) :
    ∃ Y, Admissible v Y ∧ x < potential v Y := by
  have hn : ∀ i g, 0 ≤ v i g := fun i g => (hp i g).le
  by_cases hRP : ∀ g ∈ R, val (v 0) (R.erase g) ≤ val (v 0) P
  · by_cases hRQ : ∀ g ∈ R, val (v 0) (R.erase g) ≤ val (v 0) Q
    · have hA0 : Accepts v 0 ![P,Q,R] 0 := by
        intro q g hg
        fin_cases q
        · exact val_erase_le (v 0) (hn 0) g P hg
        · exact hPQ g hg
        · exact hRP g hg
      have hA1 : Accepts v 0 ![P,Q,R] 1 := by
        intro q g hg
        fin_cases q
        · exact hQP g hg
        · exact val_erase_le (v 0) (hn 0) g Q hg
        · exact hRQ g hg
      exact ⟨![P,Q,R], ⟨hfull,hA0,hA1,hR⟩, lt_min hP hQ⟩
    · push Not at hRQ
      obtain ⟨g,hg,hgval⟩ := hRQ
      have hRv : x < val (v 0) R :=
        hQ.trans (hgval.trans_le (val_erase_le (v 0) (hn 0) g R hg))
      apply rebalance_above v hp ![P,Q,R] hfull x
      intro i
      fin_cases i <;> assumption
  · push Not at hRP
    obtain ⟨g,hg,hgval⟩ := hRP
    have hRv : x < val (v 0) R :=
      hP.trans (hgval.trans_le (val_erase_le (v 0) (hn 0) g R hg))
    apply rebalance_above v hp ![P,Q,R] hfull x
    intro i
    fin_cases i <;> assumption

end AllocationTheory.AllInventory

namespace AllocationTheory.AllInventory
variable {k : Nat}

theorem least_head_dominates (v : (Agent → Fin (k+3) → ℝ)) (hp : Positive v)
    (X : (Agent → Finset (Fin (k+3)))) (i : Agent)
    (hZ : Accepts v i X 2) (h0 : ¬ Accepts v i X 0) (h1 : ¬ Accepts v i X 1) :
    ∃ g ∈ X 2, (∀ t ∈ X 2, v i g ≤ v i t) ∧
      val (v i) (X 0) < val (v i) ((X 2).erase g) ∧
      val (v i) (X 1) < val (v i) ((X 2).erase g) := by
  classical
  have hn : ∀ g, 0 ≤ v i g := fun g => (hp i g).le
  have hne : (X 2).Nonempty := by
    by_contra hempty
    have he : X 2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
    apply h0
    intro q g hg
    have h := hZ q g hg
    have hx := val_nonneg (v i) hn (X 0)
    simp only [he, val_empty] at h
    exact h.trans hx
  obtain ⟨g,hg,hmin⟩ := Finset.exists_min_image (X 2) (v i) hne
  have hh : ∀ t ∈ X 2,
      val (v i) ((X 2).erase t) ≤ val (v i) ((X 2).erase g) := by
    intro t ht
    have he1 := val_erase (v i) g (X 2) hg
    have he2 := val_erase (v i) t (X 2) ht
    have hp' := hmin t ht
    linarith
  refine ⟨g,hg,hmin,?_⟩
  by_cases hxy : val (v i) (X 0) ≤ val (v i) (X 1)
  · have hy : val (v i) (X 1) < val (v i) ((X 2).erase g) := by
      by_contra hbad
      have hle := le_of_not_gt hbad
      apply h1
      intro q t ht
      fin_cases q
      · exact (val_erase_le (v i) hn t (X 0) ht).trans hxy
      · exact val_erase_le (v i) hn t (X 1) ht
      · exact (hh t ht).trans hle
    exact ⟨hxy.trans_lt hy,hy⟩
  · have hyx : val (v i) (X 1) ≤ val (v i) (X 0) := (le_of_not_ge hxy)
    have hx : val (v i) (X 0) < val (v i) ((X 2).erase g) := by
      by_contra hbad
      have hle := le_of_not_gt hbad
      apply h0
      intro q t ht
      fin_cases q
      · exact val_erase_le (v i) hn t (X 0) ht
      · exact (val_erase_le (v i) hn t (X 1) ht).trans hyx
      · exact (hh t ht).trans hle
    exact ⟨hx,hyx.trans_lt hx⟩

theorem maximal_admissible_ordered (v : (Agent → Fin (k+3) → ℝ)) (hp : Positive v)
    (hgen : DistinctRow (v 0)) :
    ∃ X, Admissible v X ∧ 0 < potential v X ∧
      val (v 0) (X 0) < val (v 0) (X 1) ∧
      ∀ Y, Admissible v Y → potential v Y ≤ potential v X := by
  classical
  let owner (g : Fin (k+3)) : Agent := if g.val=0 then 0 else if g.val=1 then 1 else 2
  let initial (i : Agent) := Finset.univ.filter (fun g : Fin (k+3) => owner g=i)
  have hinit : Full initial := by
    refine ⟨fun i => Finset.subset_univ _, fun g _ => ⟨owner g,?_,?_⟩⟩
    · simp [initial]
    · intro i hi;exact ((Finset.mem_filter.mp hi).2).symm
  have hinitpos : ∀ i, 0 < val (v 0) (initial i) := by
    intro i
    apply val_pos (v 0) (hp 0)
    refine ⟨⟨i.val,by have := i.isLt;omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    fin_cases i <;> rfl
  obtain ⟨X₀,hX₀,hφ₀⟩ := rebalance_above v hp initial hinit 0 hinitpos
  let feasible : Finset (Agent → Finset (Fin (k+3))) := Finset.univ.filter (Admissible v)
  have hX₀mem : X₀ ∈ feasible := by simp [feasible,hX₀]
  obtain ⟨X,hXmem,hmax⟩ := Finset.exists_max_image feasible (potential v) ⟨X₀,hX₀mem⟩
  have hX : Admissible v X := (Finset.mem_filter.mp hXmem).2
  have hφ : 0 < potential v X := hφ₀.trans_le (hmax X₀ hX₀mem)
  have hmax' : ∀ Y, Admissible v Y → potential v Y ≤ potential v X := by
    intro Y hY
    apply hmax Y
    simp [feasible,hY]
  have hneq : val (v 0) (X 0) ≠ val (v 0) (X 1) := by
    intro hval
    have hsets : X 0 = X 1 := hgen hval
    have hpos0 : 0 < val (v 0) (X 0) := hφ.trans_le (min_le_left _ _)
    have hne : (X 0).Nonempty := by
      by_contra hempty
      have he : X 0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
      simp [he] at hpos0
    obtain ⟨g,hg⟩ := hne
    have hg1 : g ∈ X 1 := hsets ▸ hg
    have h := full_owner_unique X hX.1 hg hg1
    norm_num at h
  by_cases hxy : val (v 0) (X 0) < val (v 0) (X 1)
  · exact ⟨X,hX,hφ,hxy,hmax'⟩
  · let s : Equiv.Perm Agent := Equiv.swap 0 1
    let Y := reorder X s
    have hYφ : potential v Y = potential v X := by
      simp [potential,Y,reorder,s,min_comm]
    have hY0 : Accepts v 0 Y 0 := by
      apply (accepts_reorder v 0 X s 0).mpr
      simpa [s] using hX.2.2.1
    have hY1 : Accepts v 0 Y 1 := by
      apply (accepts_reorder v 0 X s 1).mpr
      simpa [s] using hX.2.1
    have hY2 : Accepts v 1 Y 2 ∨ Accepts v 2 Y 2 := by
      rcases hX.2.2.2 with h | h
      · left
        apply (accepts_reorder v 1 X s 2).mpr
        simpa [s, Equiv.swap_apply_def] using h
      · right
        apply (accepts_reorder v 2 X s 2).mpr
        simpa [s, Equiv.swap_apply_def] using h
    have hrev : val (v 0) (X 1) < val (v 0) (X 0) :=
      lt_of_le_of_ne (le_of_not_gt hxy) (Ne.symm hneq)
    refine ⟨Y,⟨full_reorder X hX.1 s,hY0,hY1,hY2⟩,?_,?_,?_⟩
    · rw [hYφ]
      exact hφ
    · simpa [Y,reorder,s] using hrev
    · intro Z hZ
      rw [hYφ]
      exact hmax' Z hZ

theorem first_case_improves (v : (Agent → Fin (k+3) → ℝ)) (hp : Positive v)
    (X : (Agent → Finset (Fin (k+3)))) (hX : Admissible v X)
    (hxy : val (v 0) (X 0) < val (v 0) (X 1))
    (i : Agent) (hi : i = 1 ∨ i = 2) (g : (Fin (k+3))) (hg : g ∈ X 2)
    (hY : val (v i) (X 1) < val (v i) ((X 2).erase g))
    (hmove : val (v i) (insert g (X 0)) ≤ val (v i) ((X 2).erase g)) :
    ∃ Y, Admissible v Y ∧ potential v X < potential v Y := by
  have hn : ∀ i g, 0 ≤ v i g := fun i g => (hp i g).le
  have hd02 := full_disjoint X hX.1 (i := 0) (j := 2) (by decide)
  have hg0 : g ∉ X 0 := fun h => Finset.disjoint_left.mp hd02 h hg
  have hpay : val (v 0) (X 0) < val (v 0) (insert g (X 0)) := by
    rw [val_insert (v 0) g (X 0) hg0]
    linarith [hp 0 g]
  obtain ⟨P,hP,hPpay,hPheads⟩ := minimal_paying_subset (v 0) (hn 0)
    (insert g (X 0)) (val (v 0) (X 0)) hpay
  have hPpool : P ⊆ X 0 ∪ X 2 := by
    intro t ht
    rcases Finset.mem_insert.mp (hP ht) with htg | ht0
    · subst t
      exact Finset.mem_union.mpr (Or.inr hg)
    · exact Finset.mem_union.mpr (Or.inl ht0)
  let R := (X 0 ∪ X 2) \ P
  have hZR : (X 2).erase g ⊆ R := by
    intro t ht
    obtain ⟨htg,htZ⟩ := Finset.mem_erase.mp ht
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_union.mpr (Or.inr htZ),?_⟩
    intro htP
    rcases Finset.mem_insert.mp (hP htP) with htg' | ht0
    · exact htg htg'
    · exact Finset.disjoint_left.mp hd02 ht0 htZ
  have hfull : Full (![P,X 1,R] : (Agent → Finset (Fin (k+3)))) := trim_pool_full X hX.1 P hPpool
  have hiR : Accepts v i ![P,X 1,R] 2 := by
    apply favorite_accepts v hn i ![P,X 1,R] 2
    intro q
    have hRval := val_mono (v i) (hn i) hZR
    fin_cases q
    · exact ((val_mono (v i) (hn i) hP).trans hmove).trans hRval
    · exact hY.le.trans hRval
    · exact le_rfl
  have hR : Accepts v 1 ![P,X 1,R] 2 ∨ Accepts v 2 ![P,X 1,R] 2 := by
    rcases hi with rfl | rfl
    · exact Or.inl hiR
    · exact Or.inr hiR
  have hPQ : ∀ t ∈ X 1, val (v 0) ((X 1).erase t) ≤ val (v 0) P := by
    intro t ht
    exact (hX.2.1 1 t ht).trans hPpay.le
  have hQP : ∀ t ∈ P, val (v 0) (P.erase t) ≤ val (v 0) (X 1) := by
    intro t ht
    exact (hPheads t ht).trans hxy.le
  obtain ⟨Y,hYadm,hYφ⟩ := repair_above v hp P (X 1) R hfull
    (val (v 0) (X 0)) hPpay hxy hPQ hQP hR
  refine ⟨Y,hYadm,?_⟩
  simpa [potential,min_eq_left hxy.le] using hYφ

theorem trim_expensive_piece (v : (Agent → Fin (k+3) → ℝ)) (hp : Positive v)
    (D Q E : Finset (Fin (k+3))) (hfull : Full (![D,Q,E] : (Agent → Finset (Fin (k+3)))))
    (i : Agent) (hi : i = 1 ∨ i = 2) (hacc : Accepts v i ![D,Q,E] 2)
    (x : ℝ) (hQ : x < val (v 0) Q)
    (hD : val (v 0) Q < val (v 0) D) :
    ∃ Y, Admissible v Y ∧ x < potential v Y := by
  have hn : ∀ i g, 0 ≤ v i g := fun i g => (hp i g).le
  obtain ⟨P,hPD,hPpay,hPheads⟩ := minimal_paying_subset (v 0) (hn 0) D
    (val (v 0) Q) hD
  let R := (D ∪ E) \ P
  have hPpool : P ⊆ D ∪ E := by
    intro g hg
    exact Finset.mem_union.mpr (Or.inl (hPD hg))
  have hnewfull : Full (![P,Q,R] : (Agent → Finset (Fin (k+3)))) := trim_pool_full ![D,Q,E] hfull P hPpool
  have hDE : Disjoint D E := full_disjoint ![D,Q,E] hfull (i := 0) (j := 2) (by decide)
  have hER : E ⊆ R := by
    intro g hg
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hg),?_⟩
    intro hgP
    exact Finset.disjoint_left.mp hDE (hPD hgP) hg
  have hRacc := accepts_after_trim v hn i D Q E P R hPD hER hacc
  have hR : Accepts v 1 ![P,Q,R] 2 ∨ Accepts v 2 ![P,Q,R] 2 := by
    rcases hi with rfl | rfl
    · exact Or.inl hRacc
    · exact Or.inr hRacc
  have hPQ : ∀ g ∈ Q, val (v 0) (Q.erase g) ≤ val (v 0) P := by
    intro g hg
    exact (val_erase_le (v 0) (hn 0) g Q hg).trans hPpay.le
  exact repair_above v hp P Q R hnewfull x (hQ.trans hPpay) hQ hPQ hPheads hR

def SecondTerminal (v : Agent → Fin (k+3) → ℝ) (middle : Finset (Fin (k+3))) : Prop :=
  ∃ Y, Full Y ∧ EFX v Y ∧ Y 0=middle ∧ Accepts v 1 Y 2

theorem fair_reordered (v : Agent → Fin (k+3) → ℝ) (W : Agent → Finset (Fin (k+3)))
    (p : Equiv.Perm Agent) (acc : ∀ i, Accepts v i W (p i)) : EFX v (reorder W p) := by
  intro i j g hg;exact acc i (p j) g hg

theorem second_case_or_improves (v : (Agent → Fin (k+3) → ℝ)) (hp : Positive v)
    (X : (Agent → Finset (Fin (k+3)))) (hX : Admissible v X)
    (hxy : val (v 0) (X 0) < val (v 0) (X 1))
    (g₁ g₂ : (Fin (k+3))) (hg₁ : g₁ ∈ X 2) (hg₂ : g₂ ∈ X 2)
    (hY₁ : val (v 1) (X 1) < val (v 1) ((X 2).erase g₁))
    (hY₂ : val (v 2) (X 1) < val (v 2) ((X 2).erase g₂))
    (hmove₁ : val (v 1) ((X 2).erase g₁) < val (v 1) (insert g₁ (X 0)))
    (hmove₂ : val (v 2) ((X 2).erase g₂) < val (v 2) (insert g₂ (X 0))) :
    SecondTerminal v (X 1) ∨ ∃ Y, Admissible v Y ∧ potential v X < potential v Y := by
  classical
  have hn : ∀ i g, 0 ≤ v i g := fun i g => (hp i g).le
  have hdXZ := full_disjoint X hX.1 (i := 0) (j := 2) (by decide)
  have hg₁X : g₁ ∉ X 0 := fun h => Finset.disjoint_left.mp hdXZ h hg₁
  have hg₂X : g₂ ∉ X 0 := fun h => Finset.disjoint_left.mp hdXZ h hg₂
  let S := X 0 ∪ X 2
  let T : Fin 2 → Finset (Fin (k+3)) := ![insert g₁ (X 0), (X 2).erase g₁]
  have hT : PartitionOn S T := by
    apply partition_two
    · apply Finset.disjoint_left.mpr
      intro t ht₀ ht₂
      obtain ⟨htg,htZ⟩ := Finset.mem_erase.mp ht₂
      rcases Finset.mem_insert.mp ht₀ with htg' | htX
      · exact htg htg'
      · exact Finset.disjoint_left.mp hdXZ htX htZ
    · change insert g₁ (X 0) ∪ (X 2).erase g₁ = X 0 ∪ X 2
      ext t
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ((htg | htX) | ⟨_,htZ⟩)
        · subst t
          exact Or.inr hg₁
        · exact Or.inl htX
        · exact Or.inr htZ
      · rintro (htX | htZ)
        · exact Or.inl (Or.inr htX)
        · by_cases htg : t = g₁
          · exact Or.inl (Or.inl htg)
          · exact Or.inr ⟨htg,htZ⟩
  let b := min (val (v 1) (T 0)) (val (v 1) (T 1))
  have hb : val (v 1) (X 1) < b := lt_min (hY₁.trans hmove₁) hY₁
  have hbfloor : ∀ i : Fin 2, b ≤ val (v 1) (T i) := by
    intro i
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  obtain ⟨U,hU,hUfloor,hUefx⟩ := balanced_partition_floor (by decide)
    (v 1) (hp 1) S T hT b hbfloor
  have hUsum : val (v 2) (U 0) + val (v 2) (U 1) =
      val (v 2) (X 0) + val (v 2) (X 2) := by
    calc
      _ = val (v 2) (U 0 ∪ U 1) :=
        (val_union (v 2) (U 0) (U 1) (partition_two_disjoint S U hU)).symm
      _ = val (v 2) S := by rw [partition_two_union S U hU]
      _ = _ := val_union (v 2) (X 0) (X 2) hdXZ
  have hCtotal : 2 * val (v 2) (X 1) < val (v 2) (U 0) + val (v 2) (U 1) := by
    have hins := val_insert (v 2) g₂ (X 0) hg₂X
    have her := val_erase (v 2) g₂ (X 2) hg₂
    linarith
  let p : Equiv.Perm (Fin 2) :=
    if val (v 2) (U 0) ≤ val (v 2) (U 1) then Equiv.refl (Fin 2)
    else Equiv.swap 0 1
  let V : Fin 2 → Finset (Fin (k+3)) := fun i => U (p i)
  have hV : PartitionOn S V := partition_reorder S U hU p
  have hVfloor : ∀ i, val (v 1) (X 1) < val (v 1) (V i) := by
    intro i
    exact hb.trans_le (hUfloor (p i))
  have hVefx : ∀ i j g, g ∈ V j → val (v 1) ((V j).erase g) ≤ val (v 1) (V i) := by
    intro i j g hg
    exact hUefx (p i) (p j) g hg
  have hVchoice : val (v 2) (V 0) ≤ val (v 2) (V 1) := by
    by_cases h : val (v 2) (U 0) ≤ val (v 2) (U 1)
    · simp [V,p,h]
    · simpa [V,p,h] using (le_of_not_ge h)
  have hVsum : val (v 2) (V 0) + val (v 2) (V 1) =
      val (v 2) (U 0) + val (v 2) (U 1) := by
    by_cases h : val (v 2) (U 0) ≤ val (v 2) (U 1)
    · simp [V,p,h]
    · simp [V,p,h,add_comm]
  have hCfloor : val (v 2) (X 1) < val (v 2) (V 1) := by linarith
  let W : (Agent → Finset (Fin (k+3))) := ![V 0, X 1, V 1]
  have hW : Full W := full_from_pool X hX.1 V hV
  have hB : Accepts v 1 W 0 := by
    intro q g hg
    fin_cases q
    · exact val_erase_le (v 1) (hn 1) g (V 0) hg
    · exact (val_erase_le (v 1) (hn 1) g (X 1) hg).trans (hVfloor 0).le
    · exact hVefx 0 1 g hg
  have hC : Accepts v 2 W 2 := by
    intro q g hg
    fin_cases q
    · exact (val_erase_le (v 2) (hn 2) g (V 0) hg).trans hVchoice
    · exact (val_erase_le (v 2) (hn 2) g (X 1) hg).trans hCfloor.le
    · exact val_erase_le (v 2) (hn 2) g (V 1) hg
  by_cases hA : Accepts v 0 W 1
  · left
    let flip : Equiv.Perm Agent := Equiv.ofBijective ![1,0,2] (by decide)
    have acc : ∀ i, Accepts v i W (flip i) := by intro i;fin_cases i <;> assumption
    have other : Accepts v 1 W 2 := by
      intro q g hg
      fin_cases q
      · exact hVefx 1 0 g hg
      · exact (val_erase_le (v 1) (hn 1) g (X 1) hg).trans (hVfloor 1).le
      · exact val_erase_le (v 1) (hn 1) g (V 1) hg
    exact ⟨reorder W flip,full_reorder W hW flip,fair_reordered v W flip acc,rfl,
      (accepts_reorder v 1 W flip 2).mpr other⟩
  · right
    unfold Accepts at hA
    push Not at hA
    obtain ⟨q,g,hg,hgval⟩ := hA
    have hφX : potential v X = val (v 0) (X 0) := min_eq_left hxy.le
    rw [hφX]
    fin_cases q
    · have hD : val (v 0) (X 1) < val (v 0) (V 0) :=
        hgval.trans_le (val_erase_le (v 0) (hn 0) g (V 0) hg)
      exact trim_expensive_piece v hp (V 0) (X 1) (V 1) hW 2
        (Or.inr rfl) hC (val (v 0) (X 0)) hxy hD
    · have hself := val_erase_le (v 0) (hn 0) g (X 1) hg
      exact False.elim (not_lt_of_ge hself hgval)
    · have hD : val (v 0) (X 1) < val (v 0) (V 1) :=
        hgval.trans_le (val_erase_le (v 0) (hn 0) g (V 1) hg)
      have hWswap : Full (![V 1,X 1,V 0] : (Agent → Finset (Fin (k+3)))) := by
        apply full_three (V 1) (X 1) (V 0)
          (full_disjoint W hW (i := 2) (j := 1) (by decide))
          (full_disjoint W hW (i := 2) (j := 0) (by decide))
          (full_disjoint W hW (i := 1) (j := 0) (by decide))
        intro t
        rcases full_cover W hW t with ht₀ | ht₁ | ht₂
        · exact Or.inr (Or.inr ht₀)
        · exact Or.inr (Or.inl ht₁)
        · exact Or.inl ht₂
      have hBswap : Accepts v 1 ![V 1,X 1,V 0] 2 := by
        intro r t ht
        fin_cases r
        · exact hB 2 t ht
        · exact hB 1 t ht
        · exact hB 0 t ht
      exact trim_expensive_piece v hp (V 1) (X 1) (V 0) hWswap 1
        (Or.inl rfl) hBswap (val (v 0) (X 0)) hxy hD

theorem positive_generic_efx (v : (Agent → Fin (k+3) → ℝ)) (hp : Positive v)
    (hgen : DistinctRow (v 0)) : HasEFX v := by
  classical
  by_contra hnone
  have hn : ∀ i g, 0 ≤ v i g := fun i g => (hp i g).le
  obtain ⟨X,hX,_hφ,hxy,hmax⟩ := maximal_admissible_ordered v hp hgen
  have hfailed := failed_matching_pattern (fun i p => Accepts v i X p)
    hX.2.1 hX.2.2.1 hX.2.2.2 (exists_accepts v hn 1 X) (exists_accepts v hn 2 X)
    (fun hm => hnone (matchingPattern_hasEFX v X hX.1 hm))
  obtain ⟨g₁,hg₁,_hmin₁,_hX₁,hY₁⟩ :=
    least_head_dominates v hp X 1 hfailed.1.1 hfailed.1.2.1 hfailed.1.2.2
  obtain ⟨g₂,hg₂,_hmin₂,_hX₂,hY₂⟩ :=
    least_head_dominates v hp X 2 hfailed.2.1 hfailed.2.2.1 hfailed.2.2.2
  by_cases hcase₁ : val (v 1) (insert g₁ (X 0)) ≤ val (v 1) ((X 2).erase g₁)
  · obtain ⟨Y,hY,hφ⟩ := first_case_improves v hp X hX hxy 1 (Or.inl rfl)
      g₁ hg₁ hY₁ hcase₁
    exact not_lt_of_ge (hmax Y hY) hφ
  · by_cases hcase₂ : val (v 2) (insert g₂ (X 0)) ≤ val (v 2) ((X 2).erase g₂)
    · obtain ⟨Y,hY,hφ⟩ := first_case_improves v hp X hX hxy 2 (Or.inr rfl)
        g₂ hg₂ hY₂ hcase₂
      exact not_lt_of_ge (hmax Y hY) hφ
    · rcases second_case_or_improves v hp X hX hxy g₁ g₂ hg₁ hg₂ hY₁ hY₂
        (lt_of_not_ge hcase₁) (lt_of_not_ge hcase₂) with h | ⟨Y,hY,hφ⟩
      · obtain ⟨Y,full,fair,_,_⟩ := h
        exact hnone ⟨Y,full,fair⟩
      · exact not_lt_of_ge (hmax Y hY) hφ

end AllocationTheory.AllInventory
