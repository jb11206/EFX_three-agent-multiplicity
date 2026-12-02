import MinimumMultiplicity.ExteriorGeometry.MixedVeto
namespace AllocationTheory.AllInventory.MixedOne
open Finset
open AllocationTheory.ManyCrossing (CrossFamily)
variable {k:Nat}
local notation "G" => Fin (k+3)

structure Layout (Q K P:Finset G) (x:G) : Prop where
  q:Q.Nonempty
  together:K∪insert x P=univ\Q
  chooserStock:FloorTrim.Cut univ Q K (insert x P)
  absent:∀j,last Q K P x j≠Q
  added:Full (MixedOne.added Q K P x)
  transfer:¬insert x P⊆insert x K
  apart:∀a∈K,a∉P
  crossing:∀a∈K,CrossFamily (univ\Q) {(K,insert x P)} (insert a P) (insert x (K.erase a))

variable {v : Agent → Fin (k+3) → ℝ} {b : Agent → ℝ} {Q K P : Finset (Fin (k+3))} {x : Fin (k+3)}

theorem Cup.impossible (t:Cup (k:=k) v b Q K P x) (l:Layout Q K P x) : False := by
  obtain ⟨a,ma,veto⟩:=t.veto l.absent l.added l.transfer
  let X:=first Q K P x;let Y:=last Q K P x
  let old:Finset (Finset G × Finset G):={(K,insert x P)}
  have cat:CoveredCoSeats X Y Q old:=by
    intro T ticket
    rcases ticket with ⟨_,⟨j,eq⟩⟩|⟨⟨j,eq⟩,_⟩
    · fin_cases j
      · exact Or.inl eq.symm
      · exact Or.inr ⟨(K,insert x P),mem_singleton_self _,Or.inl eq.symm⟩
      · exact Or.inr ⟨(K,insert x P),mem_singleton_self _,Or.inr eq.symm⟩
    · exact (l.absent j eq).elim
  have roof:val (v 2) P<min (val (v 2) (insert a P)) (val (v 2) (insert x (K.erase a))):=by
    refine lt_min ?_ veto
    rw [val_insert _ _ _ (l.apart a ma)]
    linarith [t.state.pos 2 a]
  have smaller:val (v 2) Q≤val (v 2) P:=by
    have d:=t.state.fairY 2 0 x (mem_insert_self ..)
    change val (v 2) ((insert x Q).erase x)≤val (v 2) P at d
    rwa [erase_insert t.qx] at d
  refine crossing_balance_ticket v t.state 0 2 1 (by decide) (by decide) (by decide)
    Q (insert a P) (insert x (K.erase a)) K (insert x P) l.q old (l.crossing a ma) cat
    (Or.inl ⟨0,rfl⟩) ?_ t.exact0.ge ?_ l.chooserStock ?_
  · intro T ht
    obtain rfl:=mem_singleton.mp ht
    exact l.together
  · intro T ht
    unfold crossingHeadSet at ht
    rcases mem_union.mp ht with h|h
    · obtain ⟨g,hg,rfl⟩:=mem_image.mp h
      exact ((val_erase_le _ (fun g=>(t.state.pos 2 g).le) _ _ hg).trans smaller).trans_lt roof
    · obtain ⟨U,hu,h⟩:=mem_biUnion.mp h
      obtain rfl:=mem_singleton.mp hu
      rcases mem_union.mp h with h|h
      · obtain ⟨g,hg,rfl⟩:=mem_image.mp h
        exact ((val_erase_le _ (fun g=>(t.state.pos 2 g).le) _ _ hg).trans t.first_data.2.1.le).trans_lt roof
      · obtain ⟨g,hg,rfl⟩:=mem_image.mp h
        exact (t.first_data.2.2.2 g hg).trans_lt roof
  · intro g hg
    exact le_min (t.state.fairX 1 0 g hg) (t.active 0 g hg)

end AllocationTheory.AllInventory.MixedOne
