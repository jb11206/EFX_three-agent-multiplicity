import MinimumMultiplicity.AllocationTheory.ChartCoseat

namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

private theorem label_order (i j o : Agent)
    (ij : i≠j) (io : i≠o) (jo : j≠o) :
    Function.Bijective (![i,j,o] : Agent → Agent) := by
  apply Finite.injective_iff_bijective.mp
  intro a b h
  fin_cases a <;> fin_cases b <;> try rfl
  · exact False.elim (ij h)
  · exact False.elim (io h)
  · exact False.elim (ij h.symm)
  · exact False.elim (jo h)
  · exact False.elim (io h.symm)
  · exact False.elim (jo h.symm)

theorem paid_outside_swap_accepts (v : Price) (pos : Positive v)
    (i j o : Agent) (ij : i≠j) (io : i≠o) (jo : j≠o)
    (X Z : Bills) (xf : Full X) (xe : EFX v X)
    (g h : G) (hg : g∈X j) (hh : h∈X o)
    (stay : Z i=X i) (left : Z j=insert h ((X j).erase g))
    (right : Z o=insert g ((X o).erase h))
    (pj : v j g≤v j h) (po : v o h≤v o g) :
    Accepts v j Z j ∧ Accepts v o Z o := by
  let r : Equiv.Perm Agent := Equiv.ofBijective ![i,j,o] (label_order i j o ij io jo)
  have all (u : Agent) : u=i ∨ u=j ∨ u=o := by
    obtain ⟨q,hq⟩ := r.surjective u
    fin_cases q
    · exact Or.inl hq.symm
    · exact Or.inr (Or.inl hq.symm)
    · exact Or.inr (Or.inr hq.symm)
  have ng : g∉X o := fun x => disjoint_left.mp (full_disjoint X xf jo) hg x
  have nh : h∉X j := fun x => disjoint_left.mp (full_disjoint X xf jo) x hh
  have decompL : insert g ((X j).erase g)=X j := insert_erase hg
  have decompR : insert h ((X o).erase h)=X o := insert_erase hh
  have growsL : val (v j) (X j)≤val (v j) (Z j) := by
    have eq := val_erase (v j) g (X j) hg
    rw [left,val_insert _ _ _ (fun z => nh (mem_erase.mp z).2)]
    linarith
  have growsR : val (v o) (X o)≤val (v o) (Z o) := by
    have eq := val_erase (v o) h (X o) hh
    rw [right,val_insert _ _ _ (fun z => ng (mem_erase.mp z).2)]
    linarith
  have accL : Accepts v j Z j := by
    intro a t mem
    rcases all a with e | e | e
    · subst a
      rw [stay] at mem ⊢
      exact (xe j i t mem).trans growsL
    · subst a
      exact val_erase_le (v j) (fun u => (pos j u).le) _ _ mem
    · subst a
      rw [right] at mem ⊢
      obtain ⟨q,hq,fee⟩ := StationarySwitch.insert_head_mono (v j)
        (T:=(X o).erase h) (p:=h) (q:=g) (by simp) (fun z => ng (mem_erase.mp z).2) pj t mem
      rw [decompR] at hq fee
      exact fee.trans ((xe j o q hq).trans growsL)
  have accR : Accepts v o Z o := by
    intro a t mem
    rcases all a with e | e | e
    · subst a
      rw [stay] at mem ⊢
      exact (xe o i t mem).trans growsR
    · subst a
      rw [left] at mem ⊢
      obtain ⟨q,hq,fee⟩ := StationarySwitch.insert_head_mono (v o)
        (T:=(X j).erase g) (p:=g) (q:=h) (by simp) (fun z => nh (mem_erase.mp z).2) po t mem
      rw [decompL] at hq fee
      exact fee.trans ((xe o j q hq).trans growsR)
    · subst a
      exact val_erase_le (v o) (fun u => (pos o u).le) _ _ mem
  exact ⟨accL,accR⟩

theorem paid_full_of_weak_bank_no_coseats (v : Price) {b : Agent → ℝ}
    {X Y Z : Bills} (c : QuotePair v b X Y)
    (i j o : Agent) (ij : i≠j) (io : i≠o) (jo : j≠o)
    (zf : Full Z) (weak : b i≤val (v i) (Z i)) (motion : X i≠Y i)
    (acceptJ : Accepts v j Z j) (acceptO : Accepts v o Z o)
    (noJ : ∀ T⊆Z j, AtCoseat X Y (Z i) T → False)
    (noO : ∀ T⊆Z o, AtCoseat X Y (Z i) T → False) : EFX v Z := by
  let r : Equiv.Perm Agent := Equiv.ofBijective ![i,j,o] (label_order i j o ij io jo)
  have all (u : Agent) : u=i ∨ u=j ∨ u=o := by
    obtain ⟨q,hq⟩ := r.surjective u
    fin_cases q
    · exact Or.inl hq.symm
    · exact Or.inr (Or.inl hq.symm)
    · exact Or.inr (Or.inr hq.symm)
  rcases weak.lt_or_eq with hi | same
  · apply strict_receipt v c.pos i (c.max i) Z zf ?_ hi
    intro a ne
    rcases all a with e|e|e
    · exact False.elim (ne e)
    · simpa only [e] using acceptJ
    · simpa only [e] using acceptO
  have jl := exact_old_coseat_guard v c i j o ij io jo Z zf same.symm
    (Or.inl motion) acceptO (fun T hs ht=>(noJ T hs ht).elim)
  have ol := exact_old_coseat_guard v c i o j io ij jo.symm Z zf same.symm
    (Or.inl motion) acceptJ (fun T hs ht=>(noO T hs ht).elim)
  intro a
  rcases all a with e|e|e
  · subst a
    intro d g hg
    rcases all d with ed|ed|ed
    · subst d
      exact val_erase_le (v i) (fun u=>(c.pos i u).le) g _ hg
    · subst d
      exact (val_erase_le (v i) (fun u=>(c.pos i u).le) g (Z j) hg).trans (jl.trans weak)
    · subst d
      exact (val_erase_le (v i) (fun u=>(c.pos i u).le) g (Z o) hg).trans (ol.trans weak)
  · subst a; exact acceptJ
  · subst a; exact acceptO

end AllocationTheory.AllInventory
