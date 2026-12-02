import MinimumMultiplicity.AllocationTheory.MonotoneTransport

namespace AllocationTheory.Incidence
open Finset ValuationTools.FiniteRepricing
abbrev TryFace := Bool × G
structure DuoRule where
  obs : A
  bases : List Face
  dests : List TryFace
structure Duo where
  old₁ : Nat
  old₂ : Nat
  new₁ : Nat
  new₂ : Nat
  key : List Nat
  rules : List DuoRule

def Duo.w (d : Duo) : Chart := (baseOwner d.old₁,baseOwner d.old₂)
def Duo.board (d : Duo) (alt : Bool) : Owner := baseOwner (if alt then d.new₂ else d.new₁)
def Duo.own (d : Duo) (i : A) (q : TryFace) := packet (d.board q.1) i
def Duo.head (d : Duo) (q : TryFace) :=
  (packet (d.board q.1) (d.board q.1 q.2)).erase q.2

private def cashM (v : G→ℝ) (s : Multiset G) := (s.map v).sum
private theorem appendM (v : G→ℝ) (s t : Multiset G) : cashM v (s+t)=cashM v s+cashM v t := by simp [cashM]
private def pile {T : Type} (p : T→Finset G) : List T→Multiset G
  | []=>0 | t::ts=>(p t).val+pile p ts
private theorem pile_le {T : Type} (v : Market) (i : A) (r l : T→Finset G)
    (ts : List T) (guard : ∀ t∈ts,payment v i (r t)≤payment v i (l t)) :
    cashM (v i) (pile r ts)≤cashM (v i) (pile l ts) := by
  induction ts with
  | nil => simp [pile]
  | cons a t ih => rw [pile,pile,appendM,appendM];exact add_le_add (guard a (by simp)) (ih (fun q h=>guard q (by simp [h])))
private theorem pile_lt {T : Type} (v : Market) (i : A) (r l : T→Finset G)
    {ts : List T} (ne : ts≠[]) (guard : ∀ t∈ts,payment v i (r t)<payment v i (l t)) :
    cashM (v i) (pile r ts)<cashM (v i) (pile l ts) := by
  cases ts with
  | nil => contradiction
  | cons a t =>
    rw [pile,pile,appendM,appendM]
    exact add_lt_add_of_lt_of_le (guard a (by simp)) (pile_le v i r l t (fun q h=>(guard q (by simp [h])).le))

def DuoRule.legal (r : DuoRule) (d : Duo) : Prop :=
  r.dests≠[] ∧ (∀ q∈r.bases,q.1=0 ∨ offBoard d.w q q.2≠r.obs) ∧
  pile (leftPacket d.w r.obs) r.bases + pile d.head r.dests =
    pile (rightPacket d.w) r.bases + pile (d.own r.obs) r.dests
instance (r : DuoRule) (d : Duo) : Decidable (r.legal d) := by unfold DuoRule.legal;infer_instance

theorem DuoRule.sound (r : DuoRule) (d : Duo) (hr : r.legal d) (v : Market) (nn : Nonnegative v)
    (x : Fair v d.w.1) (y : Fair v d.w.2) :
    ∃ t∈r.dests,payment v r.obs (d.head t)≤payment v r.obs (d.own r.obs t) := by
  obtain ⟨ne,legal,e⟩:=hr
  have bas : ∀ q∈r.bases,payment v r.obs (rightPacket d.w q)≤payment v r.obs (leftPacket d.w r.obs q) := by
    intro q h;by_cases pos : q.1=0
    · simpa [leftPacket,rightPacket,pos,payment,ValuationTools.TwoCuts.val] using nn r.obs q.2
    · have ij := (Or.resolve_left (legal q h) pos).symm
      have fair : Fair v (offBoard d.w q) := by unfold offBoard;split <;> assumption
      simpa [rightPacket,leftPacket,pos] using fair r.obs _ ij q.2 (Finset.mem_filter.mpr ⟨mem_univ _,rfl⟩)
  by_contra! no
  have am := pile_le v r.obs _ _ r.bases bas
  have bm := pile_lt v r.obs _ _ ne no
  have cashEq := congrArg (cashM (v r.obs)) e
  rw [appendM,appendM] at cashEq
  linarith only [am,bm,cashEq]

def DuoRule.bars (r : DuoRule) (i : A) (g : G) (j : A) (h : G) : Bool :=
  r.dests.all (fun t=> decide ((r.obs=i ∧ t=(false,g)) ∨ (r.obs=j ∧ t=(true,h))))

def Duo.gate (d : Duo) : Prop :=
  (∀ r∈d.rules,r.legal d) ∧
  (∀ i g j h, i≠d.board false g → j≠d.board true h →
    d.rules.any (fun r=>r.bars i g j h)=true)
instance (d : Duo) : Decidable d.gate := by unfold Duo.gate;infer_instance

private theorem Duo.fail {d : Duo} {v : Market} {f : Bool} (h : ¬Fair v (d.board f)) :
    ∃ (i:A) (g:G),i≠d.board f g ∧ payment v i (d.own i (f,g))<payment v i (d.head (f,g)) := by
  simp only [Fair,not_forall,not_le] at h
  obtain ⟨i,j,ne,g,gg,bill⟩:=h
  have eq := (Finset.mem_filter.mp gg).2
  exact ⟨i,g,eq ▸ ne,by simpa [Duo.own,Duo.head,eq] using bill⟩

theorem Duo.cover (d : Duo) (h : d.gate) {v : Market} (nn : Nonnegative v)
    (x : Fair v d.w.1) (y : Fair v d.w.2) : Fair v (d.board false) ∨ Fair v (d.board true) := by
  by_contra! no
  obtain ⟨i,g,ig,failed⟩:=Duo.fail no.1
  obtain ⟨j,hg,jh,failed₂⟩:=Duo.fail no.2
  have gate := h.2 i g j hg ig jh
  obtain ⟨r,rr,blocks⟩:=List.any_eq_true.mp gate
  obtain ⟨t,tin,paid⟩:=r.sound d (h.1 r rr) v nn x y
  have a := (List.all_eq_true.mp blocks) t tin
  rcases of_decide_eq_true a with ⟨oi,eq⟩|⟨oj,eq⟩
  · rw [oi,eq] at paid; exact (not_lt_of_ge paid) failed
  · rw [oj,eq] at paid; exact (not_lt_of_ge paid) failed₂

def Duo.keysOK (d : Duo) := [d.w.1,d.w.2,d.board false,d.board true].Nodup ∧ vec (cells d.w.1 d.w.2)=d.key
instance (d : Duo) : Decidable d.keysOK := by unfold Duo.keysOK;infer_instance
theorem Duo.valid (d : Duo) (h : d.gate) (names : d.keysOK) : CodePaid d.key := by
  obtain ⟨nd,key⟩:=names
  simp only [List.nodup_cons,List.mem_cons,not_or,List.nodup_nil] at nd
  refine ⟨d.w,key,?_⟩
  intro v pos _ x y
  rcases d.cover h (fun i g=>(pos i g).le) x y with q|q
  · exact three_count_of_three nd.1.1 nd.1.2.1 nd.2.1.1 x y q
  · exact three_count_of_three nd.1.1 nd.1.2.2.1 nd.2.1.2.1 x y q

end AllocationTheory.Incidence
