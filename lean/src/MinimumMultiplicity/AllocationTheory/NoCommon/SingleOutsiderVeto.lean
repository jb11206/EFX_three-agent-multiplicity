import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

namespace EFX.SingleOutsider
open Finset
variable {α:Type*} [DecidableEq α]

def price (w:α→ℝ)(S:Finset α):ℝ:=S.sum w
private theorem monotone (w:α→ℝ)(nn:∀g,0≤w g){S T:Finset α}(inc:S⊆T):
    price w S≤price w T:= sum_le_sum_of_subset_of_nonneg inc (fun g _ _=>nn g)
private theorem atom (w:α→ℝ)(nn:∀g,0≤w g){g:α}{S:Finset α}(hg:g∈S):
    w g≤price w S:=by
  have one:({g}:Finset α)⊆S:=singleton_subset_iff.mpr hg
  simpa only [price,sum_singleton] using monotone w nn one

theorem single_outsider_veto (w:α→ℝ)(nn:∀g,0≤w g)(h:α)(P R Z:Finset α)
    (apart:Disjoint P R)(outside:P∪R=insert h Z)
    (bare:∀g∈Z,price w (Z.erase g)≤w h)
    (x:α)(tail:x∈R)(least:∀g∈R,w x≤w g)
    (over:price w P<price w (R.erase x))
    (p:α)(p0:p∈P)(mixed:price w (R.erase x)<price w (insert x (P.erase p))):False:=by
  have inZ {g:α} (cut:g∈P∪R) (other:g≠h):g∈Z:=
    (mem_insert.mp (outside ▸ cut)).resolve_left other
  have hcut:h∈P∪R:=outside.symm ▸ mem_insert_self h Z
  rcases mem_union.mp hcut with hp|hr
  · have xh:x≠h:=fun e=>disjoint_left.mp apart hp (e ▸ tail)
    have xZ:=inZ (mem_union.mpr (Or.inr tail)) xh
    have contents:R.erase x⊆Z.erase x:=by
      intro g hg
      obtain ⟨gx,gr⟩:=mem_erase.mp hg
      have gh:g≠h:=fun e=>disjoint_left.mp apart hp (e ▸ gr)
      exact mem_erase.mpr ⟨gx,inZ (mem_union.mpr (Or.inr gr)) gh⟩
    exact (not_lt_of_ge ((monotone w nn contents).trans ((bare x xZ).trans (atom w nn hp)))) over
  · have pR:p∉R:=fun pr=>disjoint_left.mp apart p0 pr
    have PZ:P⊆Z:=by
      intro g gp
      exact inZ (mem_union.mpr (Or.inl gp)) (fun e=>disjoint_left.mp apart gp (e.symm ▸ hr))
    have nonneg:0≤price w P:=sum_nonneg (fun g _=>nn g)
    have tailne:(R.erase x).Nonempty:=by
      by_contra no
      have zero:R.erase x=∅:=not_nonempty_iff_eq_empty.mp no
      rw [zero] at over
      simp only [price,sum_empty] at over
      exact (not_lt_of_ge nonneg) over
    have choose:∃ y∈R,y≠h ∧ w x≤w y ∧ w h≤price w (R.erase x):=by
      by_cases eq:x=h
      · obtain ⟨y,ym⟩:=tailne
        obtain ⟨yx,yr⟩:=mem_erase.mp ym
        have cheap:=least y yr
        exact ⟨y,yr,fun yh=>yx (yh.trans eq.symm),cheap,(eq ▸ cheap).trans (atom w nn ym)⟩
      · exact ⟨x,tail,eq,le_rfl,atom w nn (mem_erase.mpr ⟨Ne.symm eq,hr⟩)⟩
    obtain ⟨y,yr,yh,cheap,high⟩:=choose
    have yZ:=inZ (mem_union.mpr (Or.inr yr)) yh
    have target:insert y (P.erase p)⊆Z.erase p:=by
      intro g hg;rcases mem_insert.mp hg with e|gp
      · subst g;exact mem_erase.mpr ⟨fun e=>pR (e ▸ yr),yZ⟩
      · obtain ⟨ne,gP⟩:=mem_erase.mp gp;exact mem_erase.mpr ⟨ne,PZ gP⟩
    have xnot:x∉P.erase p:=fun t=>disjoint_left.mp apart (mem_of_mem_erase t) tail
    have ynot:y∉P.erase p:=fun t=>disjoint_left.mp apart (mem_of_mem_erase t) yr
    have replace:price w (insert x (P.erase p))≤price w (insert y (P.erase p)):=by
      simpa only [price,sum_insert xnot,sum_insert ynot] using add_le_add cheap (le_refl (price w (P.erase p)))
    exact (not_lt_of_ge (replace.trans ((monotone w nn target).trans ((bare p (PZ p0)).trans high)))) mixed

end EFX.SingleOutsider
