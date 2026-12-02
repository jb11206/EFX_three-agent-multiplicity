import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace AllocationTheory.TwoRow
open Finset
variable {G : Type*} [DecidableEq G]
def cash (w : G → ℝ) (P : Finset G) : ℝ := ∑ g ∈ P, w g
def Pays (w : G → ℝ) (P Q : Finset G) : Prop :=
  ∀ g ∈ Q, cash w (Q.erase g) ≤ cash w P
private theorem mono (w : G → ℝ) (nn : ∀ g, 0≤w g) {P Q : Finset G} (sub : P ⊆ Q) :
    cash w P ≤ cash w Q := sum_le_sum_of_subset_of_nonneg sub (fun g _ _ => nn g)
private theorem split (w : G → ℝ) {S P : Finset G} (sub : P ⊆ S) :
    cash w P + cash w (S \ P) = cash w S := by
  simp only [cash]; rw [add_comm]; exact sum_sdiff sub
private theorem empty (w : G → ℝ) : cash w ∅=0 := by simp [cash]
private theorem nonneg (w : G → ℝ) (nn : ∀ g, 0≤w g) (S : Finset G) :
    0 ≤ cash w S := by simpa [empty] using mono w nn (empty_subset S)
private theorem diff2 {S P : Finset G} (sub : P ⊆ S) : S \ (S \ P) = P := by
  ext g; simp only [mem_sdiff]; constructor
  · rintro ⟨h,m⟩; by_contra no; exact m ⟨h,no⟩
  · intro h; exact ⟨sub h,fun e=>e.2 h⟩

theorem balance (w : G → ℝ) (nn : ∀ g, 0≤w g) (S P : Finset G) (sub : P ⊆ S)
    (nep : P.Nonempty) (neq : (S \ P).Nonempty) :
    ∃ U ⊆ S, U.Nonempty ∧ (S \ U).Nonempty ∧
      min (cash w P) (cash w (S \ P)) ≤ cash w U ∧
      min (cash w P) (cash w (S \ P)) ≤ cash w (S \ U) ∧
      Pays w U (S \ U) ∧ Pays w (S \ U) U := by
  classical
  let b := min (cash w P) (cash w (S \ P))
  let F := S.powerset.filter fun Z => Z.Nonempty ∧ (S \ Z).Nonempty ∧
    b ≤ cash w (S \ Z) ∧ cash w (S \ Z) ≤ cash w Z
  have mf (Z : Finset G) : Z ∈ F ↔ Z ⊆ S ∧ Z.Nonempty ∧ (S\Z).Nonempty ∧
      b≤cash w (S\Z) ∧ cash w (S\Z)≤cash w Z := by simp [F]
  have orient (Z : Finset G) (zs : Z⊆S) (nz : Z.Nonempty) (nc : (S\Z).Nonempty)
      (b1 : b≤cash w Z) (b2 : b≤cash w (S\Z)) :
      ∃ H ∈ F, cash w H = max (cash w Z) (cash w (S\Z)) := by
    rcases le_total (cash w (S\Z)) (cash w Z) with le|le
    · exact ⟨Z,(mf _).mpr ⟨zs,nz,nc,b2,le⟩,(max_eq_left le).symm⟩
    · refine ⟨S\Z,(mf _).mpr ?_,(max_eq_right le).symm⟩
      rw [diff2 zs]; exact ⟨sdiff_subset,nc,nz,b1,le⟩
  obtain ⟨H,hF,_⟩ := orient P sub nep neq (min_le_left _ _) (min_le_right _ _)
  obtain ⟨V,mv,best⟩ := exists_min_image F (cash w) ⟨H,hF⟩
  let F' := F.filter (fun Z => cash w Z = cash w V)
  have mv' : V ∈ F' := mem_filter.mpr ⟨mv,rfl⟩
  obtain ⟨U,mu,card⟩ := exists_min_image F' card ⟨V,mv'⟩
  have ⟨uf,eu⟩ := mem_filter.mp mu
  have ⟨us,nu,nc,fl,le⟩ := (mf _).mp uf
  refine ⟨U,us,nu,nc,fl.trans le,fl,fun g hg => (mono w nn (erase_subset g (S\U))).trans le,?_⟩
  intro g hg
  by_contra! bad
  let T := U.erase g
  have ts : T⊆S := (erase_subset g U).trans us
  have tc : S\T=insert g (S\U) := by
    ext q; by_cases e : q=g
    · subst q; simp [T,us hg]
    · simp [T,e]
  have et : cash w T + w g = cash w U := by
    exact Finset.sum_erase_add _ _ hg
  have ect : cash w (S\T) = w g + cash w (S\U) := by
    rw [tc]; simp [cash,hg]
  have nt : T.Nonempty := by
    by_contra no; have z := not_nonempty_iff_eq_empty.mp no
    have h : cash w (S\U) < cash w T := bad
    rw [z,empty] at h
    exact (not_lt_of_ge (nonneg w nn _)) h
  have nct : (S\T).Nonempty := by rw [tc]; exact insert_nonempty _ _
  have ge : cash w (S\U) ≤ cash w (S\T) := by rw [ect]; linarith [nn g]
  obtain ⟨J,jf,ej⟩ := orient T ts nt nct (fl.trans bad.le) (fl.trans ge)
  have optimal := best J jf
  rcases eq_or_lt_of_le (nn g) with zero | pos
  · have same : cash w T = cash w U := by linarith
    have rev : cash w (S\T) ≤ cash w T := by rw [ect,same,← zero,zero_add];exact le
    have mt : T ∈ F' := mem_filter.mpr ⟨(mf T).mpr ⟨ts,nt,nct,fl.trans ge,rev⟩,same.trans eu⟩
    exact (Nat.not_le_of_lt (card_erase_lt_of_mem hg)) (card T mt)
  · have small : max (cash w T) (cash w (S\T)) < cash w U :=
      max_lt (by linarith) (by have h : cash w (S\U)<cash w T := bad;linarith)
    rw [←ej,eu] at small
    exact (not_lt_of_ge optimal) small

theorem complete (a b : G → ℝ) (na : ∀ g, 0≤a g) (nb : ∀ g, 0≤b g)
    (S A B : Finset G) (asub : A⊆S) (bsub : B⊆S) (dis : Disjoint A B)
    (an : A.Nonempty) (bn : B.Nonempty) (ab : Pays a A B) (ba : Pays b B A) :
    ∃ P ⊆ S, P.Nonempty ∧ (S\P).Nonempty ∧ cash a A≤cash a P ∧ cash b B≤cash b (S\P) ∧
      Pays a P (S\P) ∧ Pays b (S\P) P := by
  classical
  have bs : B ⊆ S\A := fun g h => mem_sdiff.mpr ⟨bsub h,fun q=>disjoint_left.mp dis q h⟩
  have ast : A ⊆ S\B := fun g h => mem_sdiff.mpr ⟨asub h,fun q=>disjoint_left.mp dis h q⟩
  by_cases aHigh : cash a (S\A) ≤ cash a A
  · refine ⟨A,asub,an,bn.mono bs,le_rfl,mono b nb bs,?_,?_⟩
    · exact fun g _ => (mono a na (erase_subset g _)).trans aHigh
    · exact fun g h => (ba g h).trans (mono b nb bs)
  by_cases bHigh : cash b (S\B) ≤ cash b B
  · refine ⟨S\B,sdiff_subset,an.mono ast,?_⟩;rw [diff2 bsub]
    exact ⟨bn,mono a na ast,le_rfl,fun g h => (ab g h).trans (mono a na ast),
      fun g _ => (mono b nb (erase_subset g _)).trans bHigh⟩
  obtain ⟨U,us,nu,nc,d1,d2,f1,f2⟩ := balance a na S A asub an (bn.mono bs)
  rw [min_eq_left (le_of_not_ge aHigh)] at d1 d2
  have htotal := split b bsub
  have hpair := split b us
  rcases le_total (cash b U) (cash b (S\U)) with le | le
  · exact ⟨U,us,nu,nc,d1,by linarith [lt_of_not_ge bHigh],f1,
      fun g _ => (mono b nb (erase_subset g _)).trans le⟩
  · refine ⟨S\U,sdiff_subset,nc,?_⟩
    rw [diff2 us];exact ⟨nu,d2,by linarith [lt_of_not_ge bHigh],f2,
      fun g _ => (mono b nb (erase_subset g _)).trans le⟩

end AllocationTheory.TwoRow
