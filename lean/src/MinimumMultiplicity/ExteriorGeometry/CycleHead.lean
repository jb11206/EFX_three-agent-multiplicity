import MinimumMultiplicity.ExteriorGeometry.UniqueHigh
namespace AllocationTheory.AllInventory
open Finset
variable {k:Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

private theorem paid_raw (w:G→ℝ) (S D E:Finset G) {f:ℝ} (di:Disjoint D E) (un:D∪E=S)
    (n:D.Nonempty) (o:E.Nonempty) (p:f≤val w D) (q:f≤val w E) : TwoRow.RawFloor w S f := by
  have sub : D⊆S:=un ▸ subset_union_left
  have eq:S\D=E:=by
    rw [←un];ext g;simp only [mem_sdiff,mem_union];constructor
    · rintro ⟨h,no⟩;exact h.resolve_left no
    · intro h;exact ⟨Or.inr h,fun gd=>disjoint_left.mp di gd h⟩
  exact ⟨D,sub,n,eq ▸ o,p,eq ▸ q⟩

theorem coacceptor_head_domination (v:Price) (hp:Positive v) {b:ℝ} (mx:MaximalPotential v b)
    (Q P T:Finset G) (Y:Bills) (e:ExhaustivePair v (![Q,P,T]:Bills) Y)
    (miss:Y 0≠Q) (high:b<val (v 0) Q) (low:b≤val (v 0) T)
    (other:Accepts v 2 ![Q,P,T] 1) (nonbare:2≤P.card)
    {hQ hP:ℝ} (aQ:MaxPhysicalHead (v 1) Q hQ) (aP:MaxPhysicalHead (v 1) P hP) : hP<hQ := by
  by_contra! order
  obtain ⟨x,xx,xp⟩:=aP.1
  let U:=P.erase x
  let V:=insert x T
  have old := bank_pool_old_complement Q P T e.fullX
  have pt := full_disjoint ![Q,P,T] e.fullX (i:=1) (j:=2) (by decide)
  have xt : x∉T:=fun m=>disjoint_left.mp pt xx m
  have di : Disjoint U V := by
    refine disjoint_left.mpr ?_;intro g gu gv
    rcases mem_insert.mp gv with rfl|gt
    · exact (mem_erase.mp gu).1 rfl
    · exact disjoint_left.mp pt (mem_erase.mp gu).2 gt
  have un:U∪V=bankPool Q:=by
    rw [←old];ext g;by_cases gx:g=x
    · subst g;simp [U,V,xx]
    · simp [U,V,gx]
  have nn : U.Nonempty := by
    apply Finset.card_pos.mp;change 0<(P.erase x).card;rw [card_erase_of_mem xx];omega
  have floorU : hQ≤val (v 1) U:=order.trans xp.ge
  by_cases pays:hQ≤val (v 1) V
  · have raw:=paid_raw (v 1) _ U V di un nn (insert_nonempty ..) floorU pays
    have qn:=nonempty_receipts v hp _ e.fullX e.fairX
    obtain ⟨hc,mc⟩:=max_physical_head_exists (v 2) Q (qn 0)
    obtain ⟨g,gg,ge⟩:=mc.1
    have pu:hc≤val (v 2) P:=ge ▸ other 0 g gg
    have tv:hc≤val (v 2) T:=ge ▸ e.fairX 2 0 g gg
    have rb:=paid_raw (v 2) _ P T pt old (qn 1) (qn 2) pu tv
    exact unique_high_raw_shortfall v hp mx _ Y e high miss hQ hc aQ.2 mc.2 raw rb
  · have paid : Accepts v 1 ![Q,U,V] 1 := by
      intro j g hg;fin_cases j
      · exact (aQ.2 g hg).trans floorU
      · exact val_erase_le _ (fun g=>(hp 1 g).le) g U hg
      · exact (val_erase_le _ (fun g=>(hp 1 g).le) g V hg).trans ((lt_of_not_ge pays).le.trans floorU)
    have cap:=strict_potential_cap v hp mx Q V U
      (full_from_bank_pool di.symm ((union_comm V U).trans un)) 1 (Or.inl rfl) (by
        intro j g hg;fin_cases j
        · exact paid 0 g hg
        · exact paid 2 g hg
        · exact paid 1 g hg)
    have gain:b<val (v 0) V:=by
      change b<val (v 0) (insert x T);rw [val_insert _ _ _ xt];linarith [hp 0 x]
    exact (cap.elim high.not_ge gain.not_ge)
end AllocationTheory.AllInventory
