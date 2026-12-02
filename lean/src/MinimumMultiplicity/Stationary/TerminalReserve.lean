import MinimumMultiplicity.Stationary.HalfStock
import MinimumMultiplicity.AllocationTheory.StableSeat

namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => Agent → G → ℝ
local notation "Bills" => Agent → Finset G

private theorem reserve_identity {Q R : Finset G} (d : Disjoint Q R) {g : G} (hg : g ∈ R) :
    (Q ∪ R) \ R.erase g = insert g Q := by
  ext t
  simp only [mem_sdiff, mem_union, mem_erase, mem_insert]
  by_cases e : t = g
  · subst t
    simp [hg]
  · have no : t ∈ Q → t ∉ R := fun h u => disjoint_left.mp d h u
    simp only [e, not_false_eq_true, true_and, false_or]
    tauto

private theorem cut_on_reserve {T Q R : Finset G} (c : FloorTrim.Cut univ T Q R)
    {U : Finset G} (sub : U ⊆ Q ∪ R) : FloorTrim.Cut univ T U ((Q ∪ R) \ U) := by
  have p : Disjoint T (Q ∪ R) := disjoint_union_right.mpr ⟨c.fd,c.fe⟩
  refine ⟨p.mono_right sub,p.mono_right sdiff_subset,?_,?_⟩
  · exact disjoint_left.mpr fun g h e => (mem_sdiff.mp e).2 h
  · rw [union_assoc, union_sdiff_of_subset sub, ←union_assoc, c.full]

private theorem all_from_reserve {T Q R : Finset G} (c : FloorTrim.Cut univ T Q R) :
    Full (![T,Q,R] : Bills) := by
  refine full_three T Q R c.fd c.fe c.de ?_
  intro t
  have m : t∈T∪Q∪R := by rw [c.full]; exact mem_univ t
  simpa only [mem_union,or_assoc] using m

private theorem tail_deletions {w : G → ℝ} (nn : ∀ g, 0 ≤ w g)
    {R : Finset G} {z a x : G} (zm : z∈R) (zmin : ∀ g∈R,w z≤w g)
    (xx : x ∈ R.erase a) : val w ((R.erase a).erase x) ≤ val w (R.erase z) := by
  have xr : x∈R := mem_of_mem_erase xx
  have cut : val w ((R.erase a).erase x) ≤ val w (R.erase x) :=
    val_mono w nn (erase_subset_erase x (erase_subset a R))
  have ez := val_erase w z R zm
  have ex := val_erase w x R xr
  exact cut.trans (by linarith [zmin x xr])

theorem one_reserve_terminal (v : Price) (p : Positive v) {floor : ℝ}
    (real : MaximalPotential v floor) (T Q R : Finset G)
    (c : FloorTrim.Cut univ T Q R) (high : floor < val (v 0) T)
    {a b : G} (ha : a∈R) (hb : b∈R) (an : (R.erase a).Nonempty) (bn : (R.erase b).Nonempty)
    (bmin : ∀ g∈R,v 2 b≤v 2 g)
    (feeA feeB : ℝ)
    (hA : ∀ g∈T,val (v 1) (T.erase g)≤feeA)
    (hB : ∀ g∈T,val (v 2) (T.erase g)≤feeB)
    (rawA : feeA≤val (v 1) (R.erase a))
    (rawB : feeB≤val (v 2) (R.erase b))
    (reserve : val (v 2) (R.erase b)≤val (v 2) (insert b Q)) :
    ∃ U V : Finset G, Full (![T,U,V] : Bills) ∧ EFX v ![T,U,V] := by
  let S := Q ∪ R
  have na : ∀ g, 0 ≤ v 1 g := fun g => (p 1 g).le
  have nb : ∀ g, 0 ≤ v 2 g := fun g => (p 2 g).le
  have sa : R.erase a ⊆ S := (erase_subset ..).trans subset_union_right
  have sb : R.erase b ⊆ S := (erase_subset ..).trans subset_union_right
  have ea : S \ R.erase a = insert a Q := reserve_identity c.de ha
  have eb : S \ R.erase b = insert b Q := reserve_identity c.de hb
  have ap : (S \ R.erase a).Nonempty := by rw [ea]; exact insert_nonempty ..
  have bp : (S \ R.erase b).Nonempty := by rw [eb]; exact insert_nonempty ..
  have cmp : val (v 2) (insert b Q) ≤ val (v 2) (insert a Q) := by
    have naQ : a ∉ Q := fun x => disjoint_left.mp c.de x ha
    have nbQ : b ∉ Q := fun x => disjoint_left.mp c.de x hb
    rw [val_insert _ _ _ nbQ, val_insert _ _ _ naQ]
    linarith [bmin a ha]
  have actualA : val (v 2) (R.erase b) ≤ val (v 2) (S \ R.erase a) := by
    rw [ea]; exact reserve.trans cmp
  have actualB : val (v 2) (R.erase b) ≤ val (v 2) (S \ R.erase b) := by
    rw [eb]; exact reserve
  have other : TwoRow.Pays (v 2) (S \ R.erase a) (R.erase a) := by
    intro g hg
    exact (tail_deletions nb hb bmin hg).trans actualA
  obtain ⟨U,us,un,vn,fa,fb,pa,pb⟩ := TwoRow.funded_budget_relay
    (v 1) (v 2) na nb S (R.erase a) (R.erase b) sa sb an ap bn bp feeA feeB rawA rawB
      (rawB.trans actualB) (rawB.trans actualA) other
  let W := (![T,U,S \ U] : Bills)
  have full : Full W := all_from_reserve (cut_on_reserve c us)
  have afa : Accepts v 1 W 1 := by
    intro j g hg
    fin_cases j
    · exact (hA g hg).trans fa
    · exact val_erase_le (v 1) na g U hg
    · exact pa g hg
  have afb : Accepts v 2 W 2 := by
    intro j g hg
    fin_cases j
    · exact (hB g hg).trans fb
    · exact pb g hg
    · exact val_erase_le (v 2) nb g (S \ U) hg
  exact ⟨U,S \ U,full,strict_stable_seat v p real T U (S \ U) (cut_on_reserve c us) high afa afb⟩

end AllocationTheory.AllInventory
