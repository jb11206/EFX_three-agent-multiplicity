import MinimumMultiplicity.AllocationTheory.TwoLower
namespace AllocationTheory.AllInventory
open ValuationTools.FiniteRepricing Finset
variable {k : Nat}
local notation "Gg" => Fin (k+3)
local notation "P" => (Agent → Gg → ℝ)
local notation "B" => (Agent → Finset Gg)

noncomputable def physicalOwner (X : B) (cover : Full X) (g : Gg) : Agent :=
  (cover.2 g (Finset.mem_univ g)).choose
theorem physical_packet (X : B) (c : Full X) (i : Agent) : packet (physicalOwner X c) i = X i := by
  ext g
  have h := (c.2 g (Finset.mem_univ g)).choose_spec
  constructor
  · intro mem;have eq := (Finset.mem_filter.mp mem).2
    exact eq ▸ h.1
  · intro mem;exact Finset.mem_filter.mpr ⟨mem_univ _,(h.2 i mem).symm⟩

theorem physical_fair (v : P) (X : B) (c : Full X) (e : EFX v X) : Fair v (physicalOwner X c) := by
  intro i j _ g mem
  rw [physical_packet] at mem
  rw [physical_packet,physical_packet]
  exact e i j g mem

theorem at_least_two_plus_three (k : Nat) (v : Agent → Fin (k+3) → ℝ)
    (nn : Nonnegative v) : 2 ≤ count v := by
  apply (threshold_iff (A:=Agent) (G:=Fin (k+3)) 2).mpr _ v nn
  intro w hp gen
  classical
  have forced := not_unique w hp gen
  simp only [Unique,not_forall] at forced
  obtain ⟨X,Y,fx,ex,fy,ey,diff⟩ := forced
  let F := physicalOwner X fx
  let H := physicalOwner Y fy
  have ne : F≠H := by
    intro eq;apply diff;funext i;rw [←physical_packet X fx i,←physical_packet Y fy i]
    exact congrArg (fun t => packet t i) eq
  have sub : ({F,H}:Finset (Fin (k+3)→Agent)) ⊆ fairMaps w := by
    intro D mem;rcases Finset.mem_insert.mp mem with eq|hs
    · subst D;exact mem_filter.mpr ⟨mem_univ _,physical_fair w X fx ex⟩
    · obtain rfl := Finset.mem_singleton.mp hs
      exact mem_filter.mpr ⟨mem_univ _,physical_fair w Y fy ey⟩
  simpa [count,ne] using Finset.card_le_card sub

theorem at_least_two_all_rungs {m : Nat} (hm : 3≤m) (v : Agent → Fin m → ℝ)
    (nn : Nonnegative v) : 2 ≤ count v := by
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm] at eq
  subst m;exact at_least_two_plus_three k v nn

theorem nine_goods_two (v : Agent → Fin 9 → ℝ) (nn : Nonnegative v) : 2 ≤ count v :=
  at_least_two_all_rungs (by decide) v nn

end AllocationTheory.AllInventory
