import MinimumMultiplicity.AllocationTheory.ChartTicketCore
import MinimumMultiplicity.AllocationTheory.ExactCoseats

namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

def AtCoseat (X Y : Bills) (K T : Finset G) : Prop :=
  ((∃ a, X a=K) ∧ (∃ t, X t=T)) ∨ ((∃ a, Y a=K) ∧ (∃ t, Y t=T))

theorem exact_old_coseat_guard (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (i j o : Agent)
    (ij : i≠j) (io : i≠o) (jo : j≠o)
    (Z : Bills) (zf : Full Z) (floor : val (v i) (Z i)=b i)
    (blocked : X i≠Y i ∨ ¬ X i⊆Z j)
    (obs : Accepts v o Z o)
    (ex : ∀ T ⊆ Z j, AtCoseat X Y (Z i) T → val (v i) T≤b i) :
    val (v i) (Z j)≤b i := by
  let r : Equiv.Perm Agent := Equiv.swap 0 i
  have ri : r 0=i := Equiv.swap_apply_left ..
  let w := rowPrice r v
  let L := reorder X r
  let R := reorder Y r
  have wp : Positive w := fun a g => c.pos (r a) g
  have bmax : MaximalPotential w (b i) := c.max i
  have reprice_w : w 0=v i := by simp [w,rowPrice,ri]
  have uu (W : Bills) : reorder (reorder W r.symm) r=W := by
    funext a
    change W (r.symm (r a))=W a
    rw [Equiv.symm_apply_apply]
  have exhaust (W : Bills) (wf : Full W) (we : EFX w W) : W=L ∨ W=R := by
    rcases c.exclusive (reorder W r.symm) (full_reorder W wf r.symm)
      (fair_back v r we) with h | h
    · exact Or.inl ((uu W).symm.trans (congrArg (fun T => reorder T r) h))
    · exact Or.inr ((uu W).symm.trans (congrArg (fun T => reorder T r) h))
  have nr (T : Finset G) (ts : T⊆Z j) : ¬ TwoWith w T := by
    rintro ⟨U,V,uf,ue,vf,ve,ut,vt,uv⟩
    have old : X i=T ∧ Y i=T := by
      rcases exhaust U uf ue with rfl | rfl <;> rcases exhaust V vf ve with rfl | rfl
      · exact False.elim (uv rfl)
      · exact ⟨by simpa [L,reorder,ri] using ut,by simpa [R,reorder,ri] using vt⟩
      · exact ⟨by simpa [L,reorder,ri] using vt,by simpa [R,reorder,ri] using ut⟩
      · exact False.elim (uv rfl)
    exact blocked.elim (fun h => h (old.1.trans old.2.symm)) (fun h => h (old.1.symm ▸ ts))
  have known : OnlyCoseats w (Z i) (AtCoseat X Y (Z i)) := by
    intro W wf we k0 a
    rcases k0 with ⟨x,xe⟩
    rcases exhaust W wf we with q | q
    · subst W
      exact Or.inl ⟨⟨r x,xe⟩,⟨r a,rfl⟩⟩
    · subst W
      exact Or.inr ⟨⟨r x,xe⟩,⟨r a,rfl⟩⟩
  have outside : r.symm o≠0 := by
    intro g
    apply io.symm
    rw [←ri,←g,r.apply_symm_apply]
  have on_visitor : w (r.symm o)=v o := by simp [w,rowPrice]
  by_contra! hi
  obtain ⟨T,RR,td,ad,pot,ht⟩ :=
    trim_to_maximal_stock w wp bmax (Z i) (Z j) (Z o)
      (full_named_cut Z zf i j o ij io jo) (by rwa [reprice_w]) (by rwa [reprice_w])
      (r.symm o) outside
      (by simpa only [on_visitor,CrossingScalar.Pays,CrossingScalar.cash,val] using obs i)
      (by simpa only [on_visitor,CrossingScalar.Pays,CrossingScalar.cash,val] using obs j)
  have cmp : val (w 0) (Z i)<val (w 0) T := by
    rw [reprice_w,floor]
    exact ht
  rcases trimmed_stock_exits w wp bmax (Z i) T RR ad pot cmp with ⟨perm,fair⟩ | pair
  · let W : Bills := ![Z i,T,RR]
    have atF : reorder W perm (perm.symm 0)=Z i := by simp [reorder,W]
    have atT : reorder W perm (perm.symm 1)=T := by simp [reorder,W]
    have cat := known (reorder W perm) (full_reorder W ad.1 perm) fair
      ⟨perm.symm 0,atF⟩ (perm.symm 1)
    rw [atT] at cat
    exact (not_lt_of_ge (ex T td cat)) (by simpa only [reprice_w] using ht)
  · exact nr T td pair

end AllocationTheory.AllInventory
