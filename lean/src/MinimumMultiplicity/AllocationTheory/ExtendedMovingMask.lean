import MinimumMultiplicity.AllocationTheory.NineMask

namespace AllocationTheory.ExtendedMovingMask

open Finset
open AllocationTheory.AllInventory

abbrev Good := Fin 9
abbrev Prices := Agent → Good → ℝ
abbrev Packet := Finset Good

def coordinates (v : Prices) (b : Agent → ℝ) (i k : Nat) : ℝ :=
  if k < 10 then NineMask.coordinates v b i k
  else if ir : i < 3 then
    if g : 41 ≤ k ∧ k < 50 then
      v ⟨i,ir⟩ ⟨k-41,by omega⟩
    else 0
  else 0

def price (v : Prices) (b : Agent → ℝ) (i : Agent) (m : Nat) : ℝ :=
  NineMask.price v b i m + val (v i) (NineMask.packet (m >>> 41))

theorem copied_mask_value (v : Prices) (b : Agent → ℝ) (i : Agent) (m : Nat) :
    IntegralBounds.value 50 1 (coordinates v b i.val) m = price v b i m := by
  let w := coordinates v b i.val
  let li : i.val < 3 := i.isLt
  have first : ∑ k ∈ range 10, (IntegralBounds.digit 1 m k : ℝ) * w k =
      IntegralBounds.value 10 1 (NineMask.coordinates v b i.val) m := by
    unfold IntegralBounds.value
    apply sum_congr rfl
    intro k kk
    simp [w,coordinates,mem_range.mp kk]
  have zero : ∑ k ∈ range 31, (IntegralBounds.digit 1 m (10+k) : ℝ) * w (10+k) = 0 := by
    apply Finset.sum_eq_zero
    intro k kk
    have kn := mem_range.mp kk
    have lo : ¬10+k<10 := by omega
    have hi : ¬(41≤10+k ∧ 10+k<50) := by omega
    simp [w,coordinates,li,lo,hi]
  have shifted : ∑ k ∈ range 9, (IntegralBounds.digit 1 m (41+k) : ℝ) * w (41+k) =
      val (v i) (NineMask.packet (m >>> 41)) := by
    rw [←Fin.sum_univ_eq_sum_range]
    simp only [AllInventory.val,NineMask.packet,Finset.sum_filter]
    refine sum_congr rfl ?_
    intro g _
    have lo : ¬41+g.val<10 := by omega
    have hi : 41≤41+g.val ∧ 41+g.val<50 := by have := g.isLt; omega
    by_cases h : m.testBit (41+g.val)
    · simp [w,coordinates,li,lo,hi,h,IntegralBounds.digit,Nat.testBit_shiftRight]
    · simp [w,coordinates,li,lo,hi,h,IntegralBounds.digit,Nat.testBit_shiftRight]
  unfold IntegralBounds.value
  rw [show (50:Nat)=41+9 from rfl,Finset.sum_range_add,
      show (41:Nat)=10+31 from rfl,Finset.sum_range_add]
  change ((∑ k ∈ range 10, (IntegralBounds.digit 1 m k : ℝ) * w k) +
      (∑ k ∈ range 31, (IntegralBounds.digit 1 m (10+k) : ℝ) * w (10+k))) +
      (∑ k ∈ range 9, (IntegralBounds.digit 1 m (41+k) : ℝ) * w (41+k)) = _
  rw [first,zero,add_zero,NineMask.mask_value,shifted]
  rfl

def eval (v : Prices) (b : Agent → ℝ)
    (synthetic : Nat → Nat → Nat → Prop)
    (entry : Nat → IntegralBounds.Entry) (j : Nat) : Prop :=
  let t := entry j
  if t.priced then
    IntegralBounds.value 50 1 (coordinates v b t.row) t.right ≤
      IntegralBounds.value 50 1 (coordinates v b t.row) t.left
  else synthetic t.row t.left t.right

theorem aligned (v : Prices) (b : Agent → ℝ)
    (synthetic : Nat → Nat → Nat → Prop) (entry : Nat → IntegralBounds.Entry) :
    IntegralBounds.Aligned 50 1 entry (coordinates v b) (eval v b synthetic entry) := by
  intro j hp
  simp [eval,hp]

theorem eval_eq_natural (v : Prices) (b : Agent → ℝ)
    (synthetic : Nat → Nat → Nat → Prop) (entry : Nat → IntegralBounds.Entry)
    (j : Nat) (i : Agent) (l r : Nat)
    (e : entry j = ⟨i.val,l,r,true⟩) :
    eval v b synthetic entry j ↔ price v b i r ≤ price v b i l := by
  unfold eval
  simp only [e,ite_true]
  rw [copied_mask_value,copied_mask_value]

theorem eval_eq_syn (v : Prices) (b : Agent → ℝ)
    (syn : Nat → Nat → Nat → Prop) (entry : Nat → IntegralBounds.Entry)
    (j r l q : Nat) (d : entry j = ⟨r,l,q,false⟩) :
    eval v b syn entry j ↔ syn r l q := by
  simp [eval,d]

theorem price_without_copy (v : Prices) (b : Agent → ℝ) (i : Agent) (m : Nat)
    (zero : NineMask.packet (m >>> 41) = ∅) :
    price v b i m = NineMask.price v b i m := by
  simp [price,zero,val_empty]

theorem cancelled_extended_price (v : Prices) (b : Agent → ℝ) (i : Agent)
    (p q l r : Nat)
    (lp : NineMask.packet l=NineMask.packet p\NineMask.packet q)
    (rq : NineMask.packet r=NineMask.packet q\NineMask.packet p)
    (lp' : NineMask.packet (l >>> 41)=
      NineMask.packet (p >>> 41)\NineMask.packet (q >>> 41))
    (rq' : NineMask.packet (r >>> 41)=
      NineMask.packet (q >>> 41)\NineMask.packet (p >>> 41))
    (bl : l.testBit 9=(p.testBit 9 && !q.testBit 9))
    (br : r.testBit 9=(q.testBit 9 && !p.testBit 9)) :
    (price v b i q≤price v b i p) ↔ (price v b i r≤price v b i l) := by
  have split (A B : Packet) :
      val (v i) (A\B) + val (v i) (A∩B) = val (v i) A := by
    have d : A\(A∩B)=A\B := by
      ext g; simp only [mem_sdiff,mem_inter]; tauto
    rw [←d]
    exact Finset.sum_sdiff (inter_subset_left : A∩B⊆A)
  have old := split (NineMask.packet p) (NineMask.packet q)
  have old' := split (NineMask.packet q) (NineMask.packet p)
  have copy := split (NineMask.packet (p >>> 41)) (NineMask.packet (q >>> 41))
  have copy' := split (NineMask.packet (q >>> 41)) (NineMask.packet (p >>> 41))
  rw [inter_comm (NineMask.packet q) (NineMask.packet p)] at old'
  rw [inter_comm (NineMask.packet (q >>> 41)) (NineMask.packet (p >>> 41))] at copy'
  unfold price NineMask.price
  rw [lp,rq,lp',rq',bl,br]
  cases pl : p.testBit 9 <;> cases qr : q.testBit 9 <;> simp only [pl,qr,Bool.false_and,
    Bool.true_and,Bool.not_false,Bool.not_true, Bool.and_false,Bool.and_true, Bool.false_eq_true,
    ite_false,ite_true,add_zero] <;> constructor <;> intro h <;> linarith

theorem price_copies_same (v : Prices) (b : Agent → ℝ) (i : Agent)
    (m : Nat) (z : m.testBit 9=false)
    (cp : NineMask.packet (m >>> 41)=NineMask.packet m) :
    price v b i m = 2*val (v i) (NineMask.packet m) := by
  simp only [price,NineMask.price,z,Bool.false_eq_true,ite_false,add_zero,cp]
  ring

end AllocationTheory.ExtendedMovingMask
