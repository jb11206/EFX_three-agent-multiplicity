import MinimumMultiplicity.AllocationTheory.ChartQuote

namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

theorem row_alternate_relabel (v : Price) (r : Equiv.Perm Agent) (i : Agent)
    (X : Bills) (b : ℝ) (e : FloorAlternate v (r i) X b) :
    FloorAlternate (rowPrice r v) i (reorder X r) b := by
  obtain ⟨j,jn,ac,p,q⟩ := e
  have inv : r (r.symm j)=j := r.apply_symm_apply j
  refine ⟨r.symm j,?_ ,?_ ,p,?_⟩
  · intro h
    exact jn (by rw [←inv,h])
  · change Accepts v (r i) (reorder X r) (r.symm j)
    exact (accepts_reorder v (r i) X r _).mpr (by simpa only [inv] using ac)
  · simpa only [rowPrice,reorder,inv] using q

theorem QuotePair.labelling {v : Price} {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (r : Equiv.Perm Agent) :
    QuotePair (rowPrice r v) (b ∘ r) (reorder X r) (reorder Y r) := by
  have newFair (W : Bills) (ef : EFX v W) : EFX (rowPrice r v) (reorder W r) :=
    fun i j g hm => ef (r i) (r j) g hm
  refine ⟨fun i g => c.pos (r i) g,fun i => c.gen (r i),
    full_reorder X c.fullX r,full_reorder Y c.fullY r,newFair X c.fairX,newFair Y c.fairY,
    fun i => (row_potential_reprice v r i (b (r i))).mpr (c.max (r i)),?_,?_⟩
  · intro i
    exact (c.matched (r i)).imp (row_alternate_relabel v r i X _) (row_alternate_relabel v r i Y _)
  · intro W wf we
    have haveBack : reorder (reorder W r.symm) r=W := by
      funext a
      change W (r.symm (r a))=W a
      rw [r.symm_apply_apply]
    have outs := c.exclusive (reorder W r.symm) (full_reorder W wf r.symm) (fair_back v r we)
    rcases outs with p | q
    · exact Or.inl (haveBack.symm.trans (congrArg (fun T => reorder T r) p))
    · exact Or.inr (haveBack.symm.trans (congrArg (fun T => reorder T r) q))

end AllocationTheory.AllInventory
