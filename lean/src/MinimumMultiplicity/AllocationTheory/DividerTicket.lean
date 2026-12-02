import MinimumMultiplicity.AllocationTheory.TwoRowCompletion
namespace AllocationTheory.TwoRow
open Finset
variable {G : Type*} [DecidableEq G]

private theorem total (w : G→ℝ) {S U : Finset G} (s : U⊆S) :
    cash w U+cash w (S\U)=cash w S := by
  simp only [cash];rw [add_comm];exact sum_sdiff s
private theorem complement {S U : Finset G} (s : U⊆S) : S\(S\U)=U := by
  ext g;simp only [mem_sdiff];constructor
  · rintro ⟨h,m⟩;by_contra no;exact m ⟨h,no⟩
  · intro h;exact ⟨s h,fun m=>m.2 h⟩
private theorem cost_mono (w : G→ℝ) (nn : ∀ g,0≤w g) {P Q : Finset G} (h:P⊆Q) :
    cash w P≤cash w Q := sum_le_sum_of_subset_of_nonneg h (fun g _ _ => nn g)

theorem divider_ticket (a b : G→ℝ) (na : ∀ g,0≤a g) (nb : ∀ g,0≤b g)
    (S Z : Finset G) (zs : Z⊆S) (nz : Z.Nonempty) (nc : (S\Z).Nonempty)
    (f h : ℝ) (za : f≤cash a Z) (zc : f≤cash a (S\Z))
    (chooser : ∀ U⊆S, h≤max (cash b U) (cash b (S\U))) :
    ∃ P ⊆ S, P.Nonempty ∧ (S\P).Nonempty ∧
      f≤cash a P ∧ h≤cash b (S\P) ∧ Pays a P (S\P) ∧ Pays b (S\P) P := by
  obtain ⟨U,us,un,uc,au,ac,uv,vu⟩ := balance a na S Z zs nz nc
  have fa := le_min za zc
  have ch := chooser U us
  rcases le_total (cash b U) (cash b (S\U)) with le|le
  · rw [max_eq_right le] at ch
    exact ⟨U,us,un,uc,fa.trans au,ch,uv,fun g _ => (cost_mono b nb (erase_subset g U)).trans le⟩
  · rw [max_eq_left le] at ch
    refine ⟨S\U,sdiff_subset,uc,?_⟩
    rw [complement us]
    exact ⟨un,fa.trans ac,ch,vu,fun g _ => (cost_mono b nb (erase_subset g (S\U))).trans le⟩

theorem chooser_floor (b : G→ℝ) (nb : ∀ g, 0≤b g) (S : Finset G) (h : ℝ)
    (yes : (∃ g ∈ S,h≤b g) ∨ 2*h≤cash b S) :
    ∀ U⊆S, h≤max (cash b U) (cash b (S\U)) := by
  intro U us
  rcases yes with ⟨g,gs,fee⟩|half
  · have single : cash b {g}=b g := by simp [cash]
    by_cases gu : g∈U
    · exact (fee.trans (by simpa [single] using cost_mono b nb (singleton_subset_iff.mpr gu))).trans (le_max_left _ _)
    · have gc := mem_sdiff.mpr ⟨gs,gu⟩
      exact (fee.trans (by simpa [single] using cost_mono b nb (singleton_subset_iff.mpr gc))).trans (le_max_right _ _)
  · have eq := total b us
    rcases le_total (cash b U) (cash b (S\U)) with le|le
    · rw [max_eq_right le]; linarith
    · rw [max_eq_left le]; linarith

end AllocationTheory.TwoRow
