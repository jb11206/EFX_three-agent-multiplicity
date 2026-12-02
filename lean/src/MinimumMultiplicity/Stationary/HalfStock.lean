import MinimumMultiplicity.AllocationTheory.TwoRowCompletion

namespace AllocationTheory.TwoRow
open Finset
variable {G : Type*} [DecidableEq G]
local notation "Sets" => Finset G

omit [DecidableEq G] in
private theorem coupon_mono (w : G → ℝ) (nw : ∀ g, 0 ≤ w g)
    {A B : Sets} (inc : A ⊆ B) : cash w A ≤ cash w B :=
  sum_le_sum_of_subset_of_nonneg inc (fun g _ _ => nw g)

private theorem discount_swap {S U : Sets} (sub : U ⊆ S) : S \ (S \ U) = U := by
  ext g
  simp only [mem_sdiff]
  constructor
  · intro ⟨sg, o⟩
    by_contra ng
    exact o ⟨sg, ng⟩
  · intro ug
    exact ⟨sub ug, fun n => n.2 ug⟩

private theorem budget_total (w : G → ℝ) {S U : Sets} (sub : U ⊆ S) :
    cash w U + cash w (S \ U) = cash w S := by
  simp only [cash]
  rw [add_comm]
  exact sum_sdiff sub

theorem funded_divide_choose (a b : G → ℝ) (na : ∀ g, 0 ≤ a g) (nb : ∀ g, 0 ≤ b g)
    (S P : Sets) (sub : P ⊆ S) (pn : P.Nonempty) (qn : (S \ P).Nonempty)
    (α β : ℝ) (pfee : α ≤ cash a P) (qfee : α ≤ cash a (S \ P))
    (stock : 2 * β ≤ cash b S) :
    ∃ U ⊆ S, U.Nonempty ∧ (S \ U).Nonempty ∧
      α ≤ cash a U ∧ β ≤ cash b (S \ U) ∧ Pays a U (S \ U) ∧ Pays b (S \ U) U := by
  obtain ⟨V, vs, vn, wn, vf, wf, pv, pw⟩ := balance a na S P sub pn qn
  have gone := budget_total b vs
  have restore : S \ (S \ V) = V := discount_swap vs
  rcases le_total (cash b V) (cash b (S \ V)) with h | h
  · refine ⟨V, vs, vn, wn, (le_min pfee qfee).trans vf, ?_, pv, ?_⟩
    · linarith
    · intro g _
      exact (coupon_mono b nb (erase_subset g V)).trans h
  · refine ⟨S \ V, sdiff_subset, wn, ?_⟩
    rw [restore]
    refine ⟨vn, (le_min pfee qfee).trans wf, ?_, pw, ?_⟩
    · linarith
    · intro g _
      exact (coupon_mono b nb (erase_subset g (S \ V))).trans h

theorem funded_efx_of_half_stock (a b : G → ℝ) (na : ∀ g, 0 ≤ a g) (nb : ∀ g, 0 ≤ b g)
    (S P : Sets) (sub : P ⊆ S) (pn : P.Nonempty) (qn : (S \ P).Nonempty)
    (α β : ℝ) (pfee : α ≤ cash a P) (qfee : β ≤ cash b (S \ P))
    (stockA : 2 * α ≤ cash a S) (stockB : 2 * β ≤ cash b S) :
    ∃ U ⊆ S, U.Nonempty ∧ (S \ U).Nonempty ∧
      α ≤ cash a U ∧ β ≤ cash b (S \ U) ∧ Pays a U (S \ U) ∧ Pays b (S \ U) U := by
  classical
  by_cases da : ∃ T ⊆ S, T.Nonempty ∧ (S \ T).Nonempty ∧
      α ≤ cash a T ∧ α ≤ cash a (S \ T)
  · obtain ⟨T,ts,tn,un,ta,ua⟩ := da
    exact funded_divide_choose a b na nb S T ts tn un α β ta ua stockB
  by_cases db : ∃ T ⊆ S, T.Nonempty ∧ (S \ T).Nonempty ∧
      β ≤ cash b T ∧ β ≤ cash b (S \ T)
  · obtain ⟨T,ts,tn,un,tb,ub⟩ := db
    obtain ⟨V,vs,vn,wn,vf,wf,pv,pw⟩ := funded_divide_choose b a nb na S T ts tn un β α tb ub stockA
    refine ⟨S \ V, sdiff_subset, wn, ?_⟩
    rw [discount_swap vs]
    exact ⟨vn,wf,vf,pw,pv⟩
  · have aOwn : cash a (S \ P) ≤ cash a P := by
      by_contra! h
      exact da ⟨P,sub,pn,qn,pfee,pfee.trans h.le⟩
    have bOwn : cash b P ≤ cash b (S \ P) := by
      by_contra! h
      exact db ⟨P,sub,pn,qn,qfee.trans h.le,qfee⟩
    exact ⟨P,sub,pn,qn,pfee,qfee,
      fun g _ => (coupon_mono a na (erase_subset g (S \ P))).trans aOwn,
      fun g _ => (coupon_mono b nb (erase_subset g P)).trans bOwn⟩

theorem funded_budget_relay (a b : G → ℝ) (na : ∀ g, 0 ≤ a g) (nb : ∀ g, 0 ≤ b g)
    (S P Q : Sets) (psub : P ⊆ S) (qsub : Q ⊆ S)
    (pn : P.Nonempty) (pp : (S \ P).Nonempty) (qn : Q.Nonempty) (qq : (S \ Q).Nonempty)
    (α β : ℝ) (af : α ≤ cash a P) (bf : β ≤ cash b Q) (bq : β ≤ cash b (S \ Q))
    (bp : β ≤ cash b (S \ P)) (pay : Pays b (S \ P) P) :
    ∃ U ⊆ S, U.Nonempty ∧ (S \ U).Nonempty ∧
      α ≤ cash a U ∧ β ≤ cash b (S \ U) ∧ Pays a U (S \ U) ∧ Pays b (S \ U) U := by
  by_cases half : 2 * α ≤ cash a S
  · obtain ⟨V,vs,vn,wn,vf,wf,pv,pw⟩ := funded_divide_choose b a nb na S Q qsub qn qq β α bf bq half
    refine ⟨S \ V, sdiff_subset, wn, ?_⟩
    rw [discount_swap vs]
    exact ⟨vn,wf,vf,pw,pv⟩
  · have total := budget_total a psub
    have paysWhole : cash a (S \ P) ≤ cash a P := by linarith
    exact ⟨P,psub,pn,pp,af,bp,fun g _ => (coupon_mono a na (erase_subset g (S \ P))).trans paysWhole,pay⟩

end AllocationTheory.TwoRow
