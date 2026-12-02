import MinimumMultiplicity.AllocationTheory.CanonicalMatrix

namespace AllocationTheory.Incidence
open Finset ValuationTools.FiniteRepricing

abbrev Face := Fin 3 × G
def offBoard (w : Chart) (q : Face) : Owner := if q.1=1 then w.1 else w.2
def leftPacket (w : Chart) (i : A) (q : Face) : Finset G :=
  if q.1=0 then {q.2} else packet (offBoard w q) i
def rightPacket (w : Chart) (q : Face) : Finset G :=
  if q.1=0 then ∅ else (packet (offBoard w q) (offBoard w q q.2)).erase q.2
def eligible (w : Chart) (i : A) (q : Face) : Bool :=
  if q.1=0 then true else decide (offBoard w q q.2 ≠ i ∧ leftPacket w i q ≠ rightPacket w q)

private theorem strictFace {w : Chart} {i : A} {q : Face} {v : Market}
    (hp : Positive v) (hg : Generic v) (x : Fair v w.1) (y : Fair v w.2)
    (ok : eligible w i q=true) :
    payment v i (rightPacket w q)<payment v i (leftPacket w i q) := by
  by_cases z : q.1=0
  · simpa [leftPacket,rightPacket,z,payment,ValuationTools.TwoCuts.val] using hp i q.2
  have E : offBoard w q q.2≠i ∧ leftPacket w i q≠rightPacket w q := by
    simpa [eligible,z] using ok
  have fair : Fair v (offBoard w q) := by
    unfold offBoard;split <;> assumption
  have o := fair i _ E.1.symm q.2 (Finset.mem_filter.mpr ⟨mem_univ _,rfl⟩)
  have le : payment v i (rightPacket w q)≤payment v i (leftPacket w i q) := by
    simpa [leftPacket,rightPacket,z] using o
  exact lt_of_le_of_ne le ((hg i).ne E.2.symm)

def pooled (p : Face→Finset G) : List Face → Multiset G
  | [] => 0
  | a::b => (p a).val + pooled p b
private def bill (v : G→ℝ) (s : Multiset G) := (s.map v).sum
private theorem bill_union (v : G→ℝ) (a b : Multiset G) :
    bill v (a+b)=bill v a+bill v b := by simp [bill]
private theorem packet_bill (v : Market) (i : A) (s : Finset G) :
    bill (v i) s.val=payment v i s := rfl
private theorem poolCmp {w : Chart} {i : A} {v : Market}
    (hp : Positive v) (hg : Generic v) (x : Fair v w.1) (y : Fair v w.2)
    (qs : List Face) (ok : ∀ q∈qs, eligible w i q=true) :
    bill (v i) (pooled (rightPacket w) qs)≤bill (v i) (pooled (leftPacket w i) qs) ∧
    (qs≠[] → bill (v i) (pooled (rightPacket w) qs)<bill (v i) (pooled (leftPacket w i) qs)) := by
  induction qs with
  | nil => simp [pooled]
  | cons a t ih =>
    have o := strictFace hp hg x y (ok a (List.mem_cons_self ..))
    have tl := (ih (fun q h=>ok q (List.mem_cons_of_mem _ h))).1
    have stric := add_lt_add_of_lt_of_le o tl
    simpa only [pooled,bill_union,packet_bill,ne_eq,List.cons_ne_nil,not_false_eq_true,
      true_implies] using And.intro stric.le stric

def rowCheck (w : Chart) (i : A) (qs : List Face) : Bool :=
  !qs.isEmpty && qs.all (eligible w i) && decide (pooled (leftPacket w i) qs=pooled (rightPacket w) qs)

theorem paid_of_rowCheck {w : Chart} {i : A} {qs : List Face} (h : rowCheck w i qs=true) : Paid w := by
  intro v hp hg hX hY
  simp only [rowCheck,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,
    List.all_eq_true,decide_eq_true_eq] at h
  have notnil : qs≠[] := by cases qs <;> simp_all
  have bad := (poolCmp hp hg hX hY qs h.1.2).2 notnil
  exact False.elim (lt_irrefl _ (h.2 ▸ bad))

def baseOwner (n : Nat) (g : G) : A := ⟨n/(3^g.val)%3,Nat.mod_lt _ (by decide)⟩

structure RowReceipt where
  old₁ : Nat
  old₂ : Nat
  i : A
  faces : List Face
  key : List Nat

def RowReceipt.w (c : RowReceipt) : Chart := (baseOwner c.old₁,baseOwner c.old₂)
def RowReceipt.check (c : RowReceipt) : Bool :=
  rowCheck c.w c.i c.faces && decide (vec (cells c.w.1 c.w.2)=c.key)

theorem RowReceipt.valid (c : RowReceipt) (h : c.check=true) : CodePaid c.key := by
  simp only [RowReceipt.check,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨c.w,h.2,paid_of_rowCheck h.1⟩

end AllocationTheory.Incidence
