import MinimumMultiplicity.AllocationTheory.SingletonTerminal
namespace AllocationTheory.AllInventory
open Finset ValuationTools.FiniteRepricing
variable {k : Nat}
local notation "Gg" => Fin (k+3)
local notation "Pay" => (Agent → Gg → ℝ)
local notation "Bundle" => (Agent → Finset Gg)
theorem count_back (v : Pay) (p : Equiv.Perm Agent) : count (rowPrice p v)≤count v := by
  classical
  let K (X : Gg→Agent) := fun g => p (X g)
  have inj : Function.Injective K := fun X Y eq => funext (fun g => p.injective (congrFun eq g))
  have pk (X : Gg→Agent) (i : Agent) : packet (K X) (p i)=packet X i := by ext g;simp [K,packet]
  have good (X : Gg→Agent) (fx : Fair (rowPrice p v) X) : Fair v (K X) := by
    intro i j;obtain ⟨a,rfl⟩ := p.surjective i;obtain ⟨b,rfl⟩ := p.surjective j
    intro ne g mg;rw [pk] at mg;rw [pk,pk]
    exact fx a b (fun eq => ne (congrArg p eq)) g mg
  have sub : (fairMaps (rowPrice p v)).image K⊆fairMaps v := by
    intro X mx;obtain ⟨Y,my,rfl⟩:=mem_image.mp mx
    exact mem_filter.mpr ⟨mem_univ _,good _ (mem_filter.mp my).2⟩
  simpa only [count,Finset.card_image_of_injective _ inj] using card_le_card sub

theorem flip12_matching (v : Pay) (X : Bundle) :
    MatchingPattern (fun i j => Accepts (rowPrice flip12 v) i X j) →
      MatchingPattern (fun i j => Accepts v i X j) := by
  intro h
  rcases h with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · exact Or.inr (Or.inl ⟨a,c,b⟩)
  · exact Or.inl ⟨a,c,b⟩
  · exact Or.inr (Or.inr (Or.inr ⟨a,c,b⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨a,c,b⟩))

theorem three_if_disfavoured_house_by (v : Pay) (hp : Positive v) (X : Bundle) (hX : Admissible v X)
    (xy : val (v 0) (X 0)<val (v 0) (X 1)) (max : ∀ W, Admissible v W→potential v W≤potential v X)
    (fail : ¬MatchingPattern (fun i j => Accepts v i X j)) (wide : 3≤(X 2).card)
    (i : Agent) (out : i≠0)
    (house : ∃ a, (X 0={a} ∧ val (v i) (X 0)≤val (v i) (X 1)) ∨
                  (X 1={a} ∧ val (v i) (X 1)≤val (v i) (X 0))) : 3≤count v := by
  fin_cases i
  · exact (out rfl).elim
  · let w := rowPrice flip12 v
    have wm (W : Bundle) (h : Admissible w W) : potential w W≤potential w X :=
      max W ((flip12_admissible v W).mp h)
    exact (three_if_disfavoured_house w (fun j g => hp (flip12 j) g) X ((flip12_admissible v X).mpr hX)
      xy wm (fun h => fail (flip12_matching v X h)) wide house).trans (count_back v flip12)
  · exact three_if_disfavoured_house v hp X hX xy max fail wide house
end AllocationTheory.AllInventory
