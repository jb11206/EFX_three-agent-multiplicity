import MinimumMultiplicity.AllocationTheory.IncidenceInterface

namespace AllocationTheory.StrongPricing
open Finset ValuationTools.FiniteRepricing

section Coordinates
variable {C : Type} [Fintype C] [DecidableEq C]
def eval (c : C→ℤ) (x : C→ℝ) : ℝ := ∑ t,(c t:ℝ)*x t

private theorem perturb_eval (c : C→ℤ) (x : C→ℝ) (j : C) (d : ℝ) :
    eval c (fun t=>x t+if t=j then d else 0)=eval c x+(c j:ℝ)*d := by
  classical
  simp only [eval,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero]
  simp
omit [DecidableEq C] in
private theorem neg_eval (c : C→ℤ) (x : C→ℝ) : eval (-c) x=(-eval c x) := by
  simp [eval,Finset.sum_neg_distrib]

private theorem open_step (s : Finset (C→ℤ)) (x : C→ℝ) (j : C)
    (h : ∀ c∈s,0<eval c x) :
    ∃ d:ℝ,0<d ∧ ∀ c∈s,0<eval c (fun t=>x t+if t=j then d else 0) := by
  let L (c : C→ℤ):=eval c x/(|(c j:ℝ)|+1)
  obtain ⟨d,hd,cap⟩:=finite_positive_lower_bound s L (fun c m=>div_pos (h c m) (by positivity))
  refine ⟨d,hd,?_⟩
  intro c m
  have lower : -(c j:ℝ)≤|(c j:ℝ)| := neg_le_abs _
  have small := (le_div_iff₀ (show 0 < |(c j:ℝ)|+1 by positivity)).mp (cap c m)
  have f := mul_le_mul_of_nonneg_right lower hd.le
  rw [perturb_eval]
  nlinarith only [small,f,hd]

theorem finite_avoid (H : Finset (C→ℤ)) (s : Finset (C→ℤ)) (x : C→ℝ)
    (ok : ∀ c∈s,0<eval c x) :
    ∃ y:C→ℝ,(∀ c∈s,0<eval c y) ∧ ∀ c∈H,c≠0→eval c y≠0 := by
  classical
  induction H using Finset.induction_on generalizing s x with
  | empty => exact ⟨x,ok,by simp⟩
  | @insert c H new ih =>
    by_cases zero : c=0
    · obtain ⟨y,yes,g⟩:=ih s x ok
      exact ⟨y,yes,fun q h n=>by rcases mem_insert.mp h with rfl|old;exact (n zero).elim;exact g q old n⟩
    have seed : ∃ z:C→ℝ,(∀ q∈s,0<eval q z) ∧ eval c z≠0 := by
      by_cases good : eval c x≠0
      · exact ⟨x,ok,good⟩
      · have val0 : eval c x=0:=not_ne_iff.mp good
        have nz : ∃ j,c j≠0 := by by_contra! h; exact zero (funext h)
        obtain ⟨j,hj⟩:=nz
        obtain ⟨d,hd,rest⟩:=open_step s x j ok
        refine ⟨_,rest,?_⟩
        rw [perturb_eval,val0,zero_add];exact mul_ne_zero (by exact_mod_cast hj) hd.ne'
    obtain ⟨z,zs,zz⟩:=seed
    rcases lt_or_gt_of_ne zz with neg|pos
    · have signed : 0<eval (-c) z := by rw [neg_eval];linarith
      obtain ⟨y,keep,avoid⟩:=ih (insert (-c) s) z (fun t ht=>by rcases mem_insert.mp ht with rfl|old;exact signed;exact zs _ old)
      refine ⟨y,fun q h=>keep q (mem_insert_of_mem h),?_⟩
      intro q h nq;rcases mem_insert.mp h with rfl|old
      · have := keep (-q) (mem_insert_self ..);rw [neg_eval] at this;linarith
      · exact avoid q old nq
    · obtain ⟨y,keep,avoid⟩:=ih (insert c s) z (fun t ht=>by rcases mem_insert.mp ht with rfl|old;exact pos;exact zs _ old)
      refine ⟨y,fun q h=>keep q (mem_insert_of_mem h),?_⟩
      intro q h nq;rcases mem_insert.mp h with rfl|old
      · exact (keep q (mem_insert_self ..)).ne'
      · exact avoid q old nq
end Coordinates

variable {I G : Type} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
abbrev Form (I G : Type) := I × G → ℤ
def evalForm (c : Form I G) (v : I→G→ℝ) := eval c (fun p=>v p.1 p.2)
def Avoids (H : Finset (Form I G)) (v : I→G→ℝ) := ∀ c∈H,c≠0→evalForm c v≠0
def indicator (i : I) (S : Finset G) (p:I×G) : ℤ := if p.1=i ∧ p.2∈S then 1 else 0

private theorem bill_form (i:I) (S T : Finset G) (v : I→G→ℝ) :
    evalForm (indicator i T - indicator i S) v=payment v i T-payment v i S := by
  classical
  have each (U:Finset G) : evalForm (indicator i U) v=payment v i U := by
    simp only [evalForm,eval,Fintype.sum_prod_type,indicator,Int.cast_ite,Int.cast_one,Int.cast_zero,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_eq_single i]
    · simp [payment,ValuationTools.TwoCuts.val]
    · intro a _ ne;simp [ne]
    · simp
  simp only [evalForm,eval,Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
  exact congrArg₂ (·-·) (each T) (each S)

theorem finite_reprice (v : I→G→ℝ) (nn : Nonnegative v) (H : Finset (Form I G)) :
    ∃ w:I→G→ℝ,Positive w ∧ Generic w ∧ Preserves v w ∧ Avoids H w := by
  classical
  obtain ⟨u,up,ug,vu⟩:=pricing v nn
  let idx := (Finset.univ : Finset (I×Finset G×Finset G)).filter
    (fun p=>payment u p.1 p.2.1<payment u p.1 p.2.2)
  let c (p:I×Finset G×Finset G) := indicator p.1 p.2.2-indicator p.1 p.2.1
  let guards := idx.image c
  have old (t : Form I G) (m:t∈guards) : 0<eval t (fun p=>u p.1 p.2) := by
    obtain ⟨p,h,rfl⟩:=mem_image.mp m
    change 0<evalForm (indicator _ _-indicator _ _) u
    rw [bill_form];exact sub_pos.mpr (mem_filter.mp h).2
  obtain ⟨y,good,avoid⟩:=finite_avoid H guards (fun p=>u p.1 p.2) old
  let w : I→G→ℝ := fun i g=>y (i,g)
  have order : Preserves u w := by
    intro i S T less
    have mem : (i,S,T)∈idx := mem_filter.mpr ⟨mem_univ _,less⟩
    have h := good _ (mem_image_of_mem c mem)
    change 0<evalForm (indicator i T-indicator i S) w at h
    rw [bill_form] at h;exact sub_pos.mp h
  have wp (i:I) (g:G) : 0<w i g := by
    have h := order i ∅ {g} (by simpa [payment,ValuationTools.TwoCuts.val] using up i g)
    simpa [payment,ValuationTools.TwoCuts.val] using h
  refine ⟨w,wp,?_,fun i S T h=>order i S T (vu i S T h),avoid⟩
  intro i S T eq;by_contra ne
  have strict := lt_or_gt_of_ne ((ug i).ne ne)
  rcases strict with lo|hi
  · exact (order i S T lo).ne eq
  · exact (order i T S hi).ne eq.symm

def Bounded (B : Nat) (v : I→G→ℝ) : Prop := ∀ c : Form I G,
  (∀ p, |c p|≤ (B:ℤ)) → c≠0 → evalForm c v≠0

theorem bounded_mono {B b:Nat} {v:I→G→ℝ} (h : b≤B) (vB : Bounded B v) :
    Bounded b v := by
  intro c hc hn;exact vB c (fun p=>(hc p).trans (by exact_mod_cast h)) hn

theorem row_nonzero {B : Nat} {v:I→G→ℝ} (b : Bounded B v) (i:I) (c:G→ℤ)
    (lim : ∀ t,|c t|≤(B:ℤ)) (hn : c≠0) : (∑t,(c t:ℝ)*v i t)≠0 := by
  classical
  let d : Form I G := fun p=>if p.1=i then c p.2 else 0
  have hn' : d≠0 := by
    intro eq;apply hn;funext t
    have := congrFun eq (i,t);simpa [d] using this
  have bd (p:I×G) : |d p|≤(B:ℤ) := by
    by_cases h : p.1=i <;> simp [d,h,lim]
  have z := b d bd hn'
  have e : evalForm d v=∑t,(c t:ℝ)*v i t := by
    simp only [evalForm,eval,Fintype.sum_prod_type,d,Int.cast_ite,Int.cast_zero,ite_mul,zero_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro a _ ne;simp [ne]
    · simp
  rwa [e] at z

def boundedBank (B : Nat) : Finset (Form I G) :=
  Finset.univ.image (fun t : I×G → Fin (2*B+1) => fun p => ((t p).val:ℤ) - B)

theorem bounded_of_avoids (B : Nat) {w:I→G→ℝ} (h : Avoids (boundedBank B) w) : Bounded B w := by
  intro c bound nc
  have hh (p:I×G) := abs_le.mp (bound p)
  let t (p:I×G) : Fin (2*B+1) := ⟨(c p+B).toNat,by have := hh p;omega⟩
  apply h c _ nc
  apply Finset.mem_image.mpr
  refine ⟨t,mem_univ _,?_⟩
  funext p;dsimp [t];have := hh p;omega

theorem bounded_reprice (v : I→G→ℝ) (nn : Nonnegative v) (B : Nat) :
    ∃ w:I→G→ℝ,Positive w ∧ Generic w ∧ Preserves v w ∧ Bounded B w := by
  obtain ⟨w,p,g,ord,b⟩:=finite_reprice v nn (boundedBank B)
  exact ⟨w,p,g,ord,bounded_of_avoids B b⟩

theorem bounded_threshold (k B : Nat)
    (test : ∀ v:I→G→ℝ, Positive v → Generic v → Bounded B v → k≤count v)
    (v : I→G→ℝ) (nn : Nonnegative v) : k≤count v := by
  obtain ⟨w,p,g,ord,b⟩:=bounded_reprice v nn B
  exact (test w p g b).trans (Finset.card_le_card (inclusion v w ord))

end AllocationTheory.StrongPricing
