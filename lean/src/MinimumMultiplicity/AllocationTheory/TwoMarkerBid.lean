import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Push

namespace AllocationTheory.TwoMarker
open Finset
variable {G : Type*} [DecidableEq G]
abbrev Price (G : Type*) := Finset G → ℝ

def Covers (p : Price G) (own other : Finset G) : Prop :=
  ∀ g ∈ other, p (other.erase g) ≤ p own

structure Partial (a b c : Price G) (A B C : Finset G) : Prop where
  neA : A.Nonempty
  neB : B.Nonempty
  neC : C.Nonempty
  ab : Disjoint A B
  ac : Disjoint A C
  bc : Disjoint B C
  aB : Covers a A B
  aC : Covers a A C
  bA : Covers b B A
  bC : Covers b B C
  cA : Covers c C A
  cB : Covers c C B

theorem self (p : Price G) (h : Monotone p) (S : Finset G) : Covers p S S :=
  fun g _ => h (erase_subset g S)

theorem swap {a b c : Price G} {A B C : Finset G} (h : Partial a b c A B C) :
    Partial b a c B A C :=
  ⟨h.neB,h.neA,h.neC,h.ab.symm,h.bc,h.ac,h.bA,h.bC,h.aB,h.aC,h.cB,h.cA⟩

private theorem bare (p : Price G) (mon : Monotone p) (own : Finset G) (x : G) :
    Covers p own {x} := by
  intro g hg
  have eq : g=x := mem_singleton.mp hg
  subst g
  simpa using mon (empty_subset own)

private theorem couple (p : Price G) (mon : Monotone p) (own : Finset G) (x t : G)
    (hx : p {x}≤p own) (ht : p {t}≤p own) : Covers p own {x,t} := by
  intro g hg
  rcases mem_insert.mp hg with e|e
  · subst g
    exact (mon (by intro v hv; obtain ⟨ne,mem⟩:=mem_erase.mp hv
                   exact (mem_insert.mp mem).resolve_left ne)).trans ht
  · have e' := mem_singleton.mp e
    subst g
    exact (mon (by intro v hv; obtain ⟨ne,mem⟩:=mem_erase.mp hv
                   exact mem_singleton.mpr ((mem_insert.mp mem).resolve_right
                     (fun q => ne (mem_singleton.mp q))))).trans hx

private theorem left_charge (a b c : Price G) (ma : Monotone a) (mb : Monotone b)
    (mc : Monotone c) (x u t : G) (S : Finset G) (non : S.Nonempty)
    (xu : x ≠ u) (_xt : x ≠ t) (ut : u ≠ t) (ns : x ∉ S ∧ u ∉ S ∧ t ∉ S)
    (atc : a {t} ≤ a {x}) (bxc : b {x} ≤ b {u}) (btc : b {t} ≤ b {u})
    (fund : a {x} ≤ a S) (heads : ∀ g ∈ S,
      a (S.erase g) ≤ a {x} ∧ b (S.erase g) ≤ b {u}) :
    ∃ A B C, Partial a b c A B C ∧ c {x,t} ≤ c C := by
  classical
  by_cases fair : Covers c {x,t} S
  · refine ⟨S,{u},{x,t},?_,le_rfl⟩
    refine ⟨non,by simp,by simp,?_,?_,?_,bare a ma S u,
      couple a ma S x t fund (atc.trans fund),?_,couple b mb {u} x t bxc btc,
      fair,bare c mc {x,t} u⟩
    · simpa using ns.2.1
    · simp [disjoint_insert_right,ns.1,ns.2.2]
    · simp [xu.symm,ut]
    · exact fun g hg => (heads g hg).2
  · unfold Covers at fair
    push Not at fair
    obtain ⟨g,hg,expensive⟩ := fair
    let T := S.erase g
    have st : T ⊆ S := erase_subset _ _
    have ne : T.Nonempty := by
      by_contra h
      have eq : T=∅ := not_nonempty_iff_eq_empty.mp h
      exact (not_lt_of_ge (mc (empty_subset {x,t}))) (by simpa [←eq] using expensive)
    refine ⟨{x},{u},T,?_,expensive.le⟩
    refine ⟨by simp,by simp,ne,by simpa using xu,?_,?_,
      bare a ma {x} u,?_,bare b mb {u} x,?_,bare c mc T x,bare c mc T u⟩
    · simpa using (fun m => ns.1 (st m) : x ∉ T)
    · simpa using (fun m => ns.2.1 (st m) : u ∉ T)
    · exact fun q _ => (ma (erase_subset q T)).trans (heads g hg).1
    · exact fun q _ => (mb (erase_subset q T)).trans (heads g hg).2

private theorem joint_minimum (a b : Price G) (ma : Monotone a) (mb : Monotone b)
    (x u : G) (D : Finset G)
    (can : ∃ S ⊆ D, S.Nonempty ∧ (a {x}≤a S ∨ b {u}≤b S)) :
    ∃ W ⊆ D, W.Nonempty ∧ (a {x}≤a W ∨ b {u}≤b W) ∧
      ∀ g ∈ W, a (W.erase g)≤a {x} ∧ b (W.erase g)≤b {u} := by
  classical
  let F := D.powerset.filter fun S => S.Nonempty ∧ (a {x}≤a S ∨ b {u}≤b S)
  have memF (S : Finset G) : S ∈ F ↔ S ⊆ D ∧ S.Nonempty ∧ (a {x}≤a S ∨ b {u}≤b S) := by
    simp [F]
  obtain ⟨S,sd,sn,sf⟩ := can
  obtain ⟨W,wf,mini⟩ := Finset.exists_min_image F Finset.card ⟨S,(memF S).mpr ⟨sd,sn,sf⟩⟩
  obtain ⟨wd,wn,wf⟩ := (memF W).mp wf
  have heads (g : G) (hg : g ∈ W) : a (W.erase g)≤a {x} ∧ b (W.erase g)≤b {u} := by
    by_cases nn : (W.erase g).Nonempty
    · have no : ¬(a {x}≤a (W.erase g) ∨ b {u}≤b (W.erase g)) := by
        intro yes
        have q := mini (W.erase g) ((memF _).mpr ⟨(erase_subset _ _).trans wd,nn,yes⟩)
        exact (Nat.not_le_of_lt (card_erase_lt_of_mem hg)) q
      exact ⟨le_of_not_ge (fun h => no (Or.inl h)),le_of_not_ge (fun h => no (Or.inr h))⟩
    · have eq := not_nonempty_iff_eq_empty.mp nn
      rw [eq]
      exact ⟨ma (empty_subset _),mb (empty_subset _)⟩
  exact ⟨W,wd,wn,wf,heads⟩

theorem reserve_bid (a b c : Price G) (ma : Monotone a) (mb : Monotone b)
    (mc : Monotone c) (x u t : G) (D : Finset G)
    (xu : x ≠ u) (xt : x ≠ t) (ut : u ≠ t) (nd : x ∉ D ∧ u ∉ D ∧ t ∉ D)
    (axu : a {u} ≤ a {x}) (axt : a {t} ≤ a {x})
    (bux : b {x} ≤ b {u}) (but : b {t} ≤ b {u})
    (can : ∃ S ⊆ D, S.Nonempty ∧ (a {x}≤a S ∨ b {u}≤b S)) :
    ∃ A B C, Partial a b c A B C ∧ min (c {x,t}) (c {u,t}) ≤ c C := by
  obtain ⟨W,wd,wn,wf,heads⟩ := joint_minimum a b ma mb x u D can
  have ns : x∉W ∧ u∉W ∧ t∉W := ⟨fun h=>nd.1 (wd h),fun h=>nd.2.1 (wd h),fun h=>nd.2.2 (wd h)⟩
  rcases wf with ha|hb
  · obtain ⟨A,B,C,h,g⟩ := left_charge a b c ma mb mc x u t W wn xu xt ut ns axt bux but ha heads
    exact ⟨A,B,C,h,(min_le_left _ _).trans g⟩
  · obtain ⟨B,A,C,h,g⟩ := left_charge b a c mb ma mc u x t W wn xu.symm ut xt
      ⟨ns.2.1,ns.1,ns.2.2⟩ but axu axt hb (fun j m => ⟨(heads j m).2,(heads j m).1⟩)
    exact ⟨A,B,C,swap h,(min_le_right _ _).trans g⟩

theorem preferred_bid (a b c : Price G) (ma : Monotone a) (mb : Monotone b)
    (mc : Monotone c) (x u t d : G) (D : Finset G)
    (xu : x ≠ u) (xt : x ≠ t) (ut : u ≠ t) (dx : d ≠ x) (dt : d ≠ t)
    (nd : x ∉ D ∧ u ∉ D ∧ t ∉ D ∧ d ∉ D)
    (axt : a {t} ≤ a {x}) (aReplace : a {x} ≤ a {u,d})
    (bux : b {x} ≤ b {u}) (but : b {t} ≤ b {u}) (bud : b {d} ≤ b {u})
    (cu : c {u} ≤ c {x,t}) (cd : c {d} ≤ c {x,t})
    (can : ∃ S ⊆ D, S.Nonempty ∧ (a {x}≤a S ∨ b {u}≤b S)) :
    ∃ A B C, Partial a b c A B C ∧ c {x,t} ≤ c C := by
  classical
  obtain ⟨W,wd,wn,wf,heads⟩ := joint_minimum a b ma mb x u D can
  have ns : x∉W ∧ u∉W ∧ t∉W :=
    ⟨fun h=>nd.1 (wd h),fun h=>nd.2.1 (wd h),fun h=>nd.2.2.1 (wd h)⟩
  have dw : d∉W := fun h => nd.2.2.2 (wd h)
  rcases wf with af | bf
  · exact left_charge a b c ma mb mc x u t W wn xu xt ut ns axt bux but af heads
  by_cases fair : Covers c {x,t} W
  · refine ⟨{u,d},W,{x,t},?_,le_rfl⟩
    refine ⟨by simp,wn,by simp,?_,?_,?_,?_,couple a ma _ x t aReplace (axt.trans aReplace),
      couple b mb W u d bf (bud.trans bf),couple b mb W x t (bux.trans bf) (but.trans bf),
      couple c mc _ u d cu cd,fair⟩
    · simp [disjoint_insert_left,ns.2.1,dw]
    · simp [xu,ut.symm,dx.symm,dt.symm]
    · simp [disjoint_insert_right,ns.1,ns.2.2]
    · exact fun q hq => ((heads q hq).1).trans aReplace
  · unfold Covers at fair
    push Not at fair
    obtain ⟨g,hg,cost⟩ := fair
    let T := W.erase g
    have st : T ⊆ W := erase_subset _ _
    have ne : T.Nonempty := by
      by_contra no
      have eq : T=∅ := not_nonempty_iff_eq_empty.mp no
      have h : c {x,t} < c T := cost
      rw [eq] at h
      exact (not_lt_of_ge (mc (empty_subset {x,t}))) h
    refine ⟨{x},{u},T,?_,cost.le⟩
    refine ⟨by simp,by simp,ne,by simpa using xu,?_,?_,bare a ma {x} u,?_,
      bare b mb {u} x,?_,bare c mc T x,bare c mc T u⟩
    · simpa using (fun m => ns.1 (st m) : x ∉ T)
    · simpa using (fun m => ns.2.1 (st m) : u ∉ T)
    · exact fun q _ => (ma (erase_subset q T)).trans (heads g hg).1
    · exact fun q _ => (mb (erase_subset q T)).trans (heads g hg).2

end AllocationTheory.TwoMarker
