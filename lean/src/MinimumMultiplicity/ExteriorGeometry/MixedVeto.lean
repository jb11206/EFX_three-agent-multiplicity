import MinimumMultiplicity.ExteriorGeometry.MixedSmallCup
namespace AllocationTheory.AllInventory.MixedOne
open Finset
variable {k:Nat}
local notation "G" => Fin (k+3)
local notation "V" => Agent→G→ℝ
local notation "B" => Agent→Finset G
variable {v : Agent → Fin (k+3) → ℝ} {b : Agent → ℝ} {Q K P : Finset (Fin (k+3))} {x : Fin (k+3)}

def added (Q K P:Finset G) (x:G) : B := ![Q,insert x K,P]

theorem Cup.veto (t:Cup (k:=k) v b Q K P x) (absent:∀j,last Q K P x j≠Q)
    (full:Full (added Q K P x)) (transfer:¬insert x P⊆insert x K) :
    ∃a∈K, val (v 2) P<val (v 2) (insert x (K.erase a)) := by
  let Z:=added Q K P x
  have large:val (v 1) K≤val (v 1) (insert x K):=val_mono _ (fun g=>(t.state.pos 1 g).le) (subset_insert ..)
  have one:Accepts v 1 Z 1:=by
    intro j g hg;fin_cases j
    · exact (t.state.fairX 1 0 g hg).trans large
    · exact val_erase_le _ (fun z=>(t.state.pos 1 z).le) _ _ hg
    · exact (t.state.fairY 1 2 g hg).trans large
  have notPaid:¬∀g∈insert x K,val (v 2) ((insert x K).erase g)≤val (v 2) P:=by
    intro guard;refine t.sender_exit absent Z full rfl one ?_ transfer ?_
    · intro j g hg;fin_cases j
      · have cap:=t.state.fairY 2 0 x (mem_insert_self ..)
        change val (v 2) ((insert x Q).erase x)≤val (v 2) P at cap
        rw [erase_insert t.qx] at cap
        exact (val_erase_le _ (fun z=>(t.state.pos 2 z).le) _ _ hg).trans cap
      · exact guard g hg
      · exact val_erase_le _ (fun z=>(t.state.pos 2 z).le) _ _ hg
    · exact fun sub=>t.px (sub (mem_insert_self ..))
  push Not at notPaid
  obtain ⟨a,ma,hi⟩:=notPaid
  have ne:a≠x:=by intro eq;subst a;rw [erase_insert t.kx] at hi;exact t.first_data.2.1.not_gt hi
  refine ⟨a,(mem_insert.mp ma).resolve_left ne,?_⟩
  have setEq:(insert x K).erase a=insert x (K.erase a):=by ext g;simp [ne];aesop
  rwa [←setEq]

end AllocationTheory.AllInventory.MixedOne
