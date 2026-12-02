import MinimumMultiplicity.ExteriorGeometry.MixedCross

namespace AllocationTheory.AllInventory.MixedOne
open Finset
open AllocationTheory.ManyCrossing (CrossFamily)
variable {k:Nat}
local notation "G" => Fin (k+3)

theorem layout_of (Q K P:Finset G) (x:G) (xn:x∉Q) (xk:x∉K) (xp:x∉P)
    (Qn:Q.Nonempty) (Pn:P.Nonempty) (size:2≤K.card)
    (old:FloorTrim.Cut univ Q K (insert x P)) : Layout Q K P x := by
  have Kp:Disjoint K P:=old.de.mono_right (subset_insert ..)
  have Qp:Disjoint Q P:=old.fe.mono_right (subset_insert ..)
  have arrive:K∪insert x P=univ\Q:=by
    ext g
    simp only [mem_union,mem_sdiff,mem_univ,true_and]
    constructor
    · rintro(h|h)
      · exact fun f=>disjoint_left.mp old.fd f h
      · exact fun f=>disjoint_left.mp old.fe f h
    · intro h
      have gU:g∈Q∪K∪insert x P:=old.full ▸ mem_univ g
      simp only [mem_union] at gU;tauto
  have disjQP:Q≠P:=by intro e;obtain ⟨g,f⟩:=Qn;exact disjoint_left.mp Qp f (e ▸ f)
  have disjQK:Q≠K:=by intro e;obtain ⟨g,f⟩:=Qn;exact disjoint_left.mp old.fd f (e ▸ f)
  have move:FloorTrim.Cut univ Q (insert x K) P:=by
    refine ⟨?_,Qp,?_,?_⟩
    · apply disjoint_left.mpr
      intro g q h;rcases mem_insert.mp h with rfl|h
      · exact xn q
      · exact disjoint_left.mp old.fd q h
    · apply disjoint_left.mpr
      intro g h p;rcases mem_insert.mp h with rfl|h
      · exact xp p
      · exact disjoint_left.mp Kp h p
    · rw [←old.full];ext g;simp only [mem_union,mem_insert];tauto
  refine ⟨Qn,arrive,old,?_,?_,?_,(fun a ka pa=>disjoint_left.mp Kp ka pa),?_⟩
  · intro j;fin_cases j
    · intro h;change insert x Q=Q at h;exact xn (h ▸ mem_insert_self x Q)
    · exact disjQK.symm
    · exact disjQP.symm
  · have eq:added Q K P x=namedCut 0 1 2 Q (insert x K) P:=by funext j;fin_cases j <;>rfl
    rw [eq];exact namedCut_full 0 1 2 (by decide) (by decide) (by decide) _ _ _ move
  · intro sub;obtain ⟨g,p⟩:=Pn
    rcases mem_insert.mp (sub (mem_insert_of_mem p)) with rfl|a
    · exact xp p
    · exact disjoint_left.mp Kp a p
  intro a ka
  have nx:a≠x:=fun e=>xk (e ▸ ka)
  have na:a∉P:=fun f=>disjoint_left.mp Kp ka f
  refine ⟨?_,?_,?_⟩
  · apply disjoint_left.mpr;intro g u v
    rcases mem_insert.mp u with rfl|u
    · rcases mem_insert.mp v with e|e
      · exact nx e
      · exact (mem_erase.mp e).1 rfl
    · rcases mem_insert.mp v with rfl|v
      · exact xp u
      · exact disjoint_left.mp Kp (mem_erase.mp v).2 u
  · rw [←arrive];ext g;simp only [mem_union,mem_insert,mem_erase]
    constructor
    · rintro ((rfl|p)|(rfl|⟨_,u⟩)) <;> tauto
    · rintro (u|rfl|p)
      · by_cases eq:g=a <;>tauto
      · tauto
      · tauto
  · intro T ht;obtain rfl:=mem_singleton.mp ht
    obtain ⟨g,pg⟩:=Pn
    have non:(K.erase a).Nonempty:=by
      apply card_pos.mp
      rw [card_erase_of_mem ka];omega
    obtain ⟨u,uu⟩:=non
    exact ⟨⟨a,mem_inter.mpr ⟨mem_insert_self ..,ka⟩⟩,
      ⟨g,mem_inter.mpr ⟨mem_insert_of_mem pg,mem_insert_of_mem pg⟩⟩,
      ⟨u,mem_inter.mpr ⟨mem_insert_of_mem uu,(mem_erase.mp uu).2⟩⟩,
      ⟨x,mem_inter.mpr ⟨mem_insert_self ..,mem_insert_self ..⟩⟩⟩

end AllocationTheory.AllInventory.MixedOne
