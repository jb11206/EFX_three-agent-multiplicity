import MinimumMultiplicity.AllocationTheory.ChartQuote
import MinimumMultiplicity.AllocationTheory.MatchedMoving

namespace AllocationTheory.AllInventory.StationaryInterpolation
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => Agent → G → ℝ
local notation "Bills" => Agent → Finset G

private theorem generic_fee {v : Price} (nn : ∀ i g, 0 ≤ v i g)
    {X Z : Bills} (old : EFX v X) {i j : Agent}
    (pay : X i ⊆ Z i) (shr : Z j ⊆ X j) (g : G) (gm : g ∈ Z j) :
    val (v i) ((Z j).erase g) ≤ val (v i) (Z i) :=
  (val_mono (v i) (nn i) (Finset.erase_subset_erase g shr)).trans
    ((old i j g (shr gm)).trans (val_mono (v i) (nn i) pay))

theorem aligned_hybrids {v : Price} (nn : ∀ i g, 0 ≤ v i g)
    (K P Q D U : Finset G) (ud : U ⊆ D)
    (fX : Full (![K,P∪D,Q]:Bills)) (eX : EFX v ![K,P∪D,Q])
    (fY : Full (![K,P,Q∪D]:Bills)) (eY : EFX v ![K,P,Q∪D]) :
    Full (![K,P∪U,Q∪(D\U)]:Bills) ∧ EFX v ![K,P∪U,Q∪(D\U)] := by
  let X : Bills := ![K,P∪D,Q]
  let Y : Bills := ![K,P,Q∪D]
  let Z : Bills := ![K,P∪U,Q∪(D\U)]
  have su : Z 1 ⊆ X 1 := Finset.union_subset_union (Subset.rfl) ud
  have sv : Z 2 ⊆ Y 2 := Finset.union_subset_union (Subset.rfl) Finset.sdiff_subset
  have up : Y 1 ⊆ Z 1 := Finset.subset_union_left
  have uq : X 2 ⊆ Z 2 := Finset.subset_union_left
  have dk1 : Disjoint K (Z 1) :=
    (full_disjoint X fX (by decide : (0:Agent)≠1)).mono_right su
  have dk2 : Disjoint K (Z 2) :=
    (full_disjoint Y fY (by decide : (0:Agent)≠2)).mono_right sv
  have d1 : Disjoint (X 1) Q := full_disjoint X fX (by decide : (1:Agent)≠2)
  have d2 : Disjoint P (Y 2) := full_disjoint Y fY (by decide : (1:Agent)≠2)
  have dq : Disjoint (Z 1) (Z 2) := by
    apply Finset.disjoint_left.mpr
    intro g mem1 mem2
    change g∈P∪U at mem1
    change g∈Q∪(D\U) at mem2
    rcases Finset.mem_union.mp mem1 with p|u
    · exact Finset.disjoint_left.mp d2 p (sv mem2)
    · rcases Finset.mem_union.mp mem2 with q|z
      · exact Finset.disjoint_left.mp d1 (su mem1) q
      · exact (Finset.mem_sdiff.mp z).2 u
  have cover (g:G) : g∈K ∨ g∈P∪U ∨ g∈Q∪(D\U) := by
    obtain ⟨i,mi,_⟩ := fX.2 g (mem_univ _)
    fin_cases i
    · exact Or.inl mi
    · change g∈P∪D at mi
      rcases Finset.mem_union.mp mi with pp|dd
      · exact Or.inr (Or.inl (Finset.mem_union_left _ pp))
      · by_cases uu:g∈U
        · exact Or.inr (Or.inl (Finset.mem_union_right _ uu))
        · exact Or.inr (Or.inr (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨dd,uu⟩)))
    · exact Or.inr (Or.inr (Finset.mem_union_left _ mi))
  refine ⟨full_three _ _ _ dk1 dk2 dq cover,?_⟩
  change EFX v Z
  intro i j g gm
  fin_cases i <;> fin_cases j
  · exact generic_fee nn eX (show X 0⊆Z 0 from Subset.rfl) (show Z 0⊆X 0 from Subset.rfl) g gm
  · exact generic_fee nn eX (show X 0⊆Z 0 from Subset.rfl) su g gm
  · exact generic_fee nn eY (show Y 0⊆Z 0 from Subset.rfl) sv g gm
  · exact generic_fee nn eY up (show Z 0⊆Y 0 from Subset.rfl) g gm
  · exact val_erase_le _ (nn 1) g _ gm
  · exact generic_fee nn eY up sv g gm
  · exact generic_fee nn eX uq (show Z 0⊆X 0 from Subset.rfl) g gm
  · exact generic_fee nn eX uq su g gm
  · exact val_erase_le _ (nn 2) g _ gm

theorem aligned_many {v : Price} (nn : ∀ i g, 0 ≤ v i g)
    (K P Q D : Finset G) (many : 2≤D.card)
    (e : ExhaustivePair v ![K,P∪D,Q] ![K,P,Q∪D]) : False := by
  obtain ⟨g,h,gd,hd,gh⟩ := Finset.one_lt_card_iff.mp (by omega : 1<D.card)
  have su : ({g}:Finset G)⊆D := Finset.singleton_subset_iff.mpr gd
  have one := aligned_hybrids nn K P Q D {g} su e.fullX e.fairX e.fullY e.fairY
  have dp : Disjoint P (Q∪D) := full_disjoint (![K,P,Q∪D]:Bills) e.fullY (by decide : (1:Agent)≠2)
  have gp : g ∉ P := fun m => Finset.disjoint_left.mp dp m (Finset.mem_union_right _ gd)
  have hp : h ∉ P := fun m => Finset.disjoint_left.mp dp m (Finset.mem_union_right _ hd)
  rcases e.exhaust _ one.1 one.2 with same|same
  · have eq : P∪{g}=P∪D := congrFun same (1:Agent)
    have m : h∈P∪{g} := eq.symm ▸ Finset.mem_union_right _ hd
    exact (by simpa only [Finset.mem_union,Finset.mem_singleton,hp,gh.symm,or_self] using m : False)
  · have eq : P∪{g}=P := congrFun same (1:Agent)
    exact gp (eq ▸ Finset.mem_union_right _ (Finset.mem_singleton_self g))

end AllocationTheory.AllInventory.StationaryInterpolation
