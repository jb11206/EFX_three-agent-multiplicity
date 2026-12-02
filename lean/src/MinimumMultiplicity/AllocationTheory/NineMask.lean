import MinimumMultiplicity.AllocationTheory.ReceiptTicketCore
import MinimumMultiplicity.IntegralBounds.Bank

namespace AllocationTheory.NineMask
open Finset
open AllocationTheory.AllInventory

abbrev Good := Fin 9
abbrev Prices := Agent → Good → ℝ
abbrev Bills := Agent → Finset Good

def packet (m : Nat) : Finset Good :=
  univ.filter (fun g => m.testBit g.val)

def stock (m : Agent → Nat) : Bills := fun a => packet (m a)

def coordinates (v : Prices) (b : Agent → ℝ) (r k : Nat) : ℝ :=
  if a : r<3 then
    if t : k<9 then v ⟨r,a⟩ ⟨k,t⟩
    else if k=9 then b ⟨r,a⟩ else 0
  else 0

def eval (v : Prices) (b : Agent → ℝ)
    (synthetic : Nat → Nat → Nat → Prop)
    (entry : Nat → IntegralBounds.Entry) (j : Nat) : Prop :=
  let t := entry j
  if t.priced then
    IntegralBounds.value 10 1 (coordinates v b t.row) t.right ≤
      IntegralBounds.value 10 1 (coordinates v b t.row) t.left
  else synthetic t.row t.left t.right

theorem aligned (v : Prices) (b : Agent → ℝ)
    (synthetic : Nat → Nat → Nat → Prop) (entry : Nat → IntegralBounds.Entry) :
    IntegralBounds.Aligned 10 1 entry (coordinates v b) (eval v b synthetic entry) := by
  intro j hp
  simp [eval,hp]

theorem mask_value (v : Prices) (b : Agent → ℝ) (i : Agent) (m : Nat) :
    IntegralBounds.value 10 1 (coordinates v b i.val) m =
      val (v i) (packet m) + (if m.testBit 9 then b i else 0) := by
  unfold IntegralBounds.value
  rw [show (10:Nat)=9+1 from rfl,Finset.sum_range_succ]
  congr 1
  · rw [←Fin.sum_univ_eq_sum_range]
    simp only [AllInventory.val,packet,Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro g _
    have lt9 : g.val<9 := g.isLt
    have li : i.val<3 := i.isLt
    by_cases h : m.testBit g.val
    · simp [IntegralBounds.digit,coordinates,li,lt9,h]
    · simp [IntegralBounds.digit,coordinates,li,lt9,h]
  · have li : i.val<3 := i.isLt
    by_cases h : m.testBit 9 <;> simp [IntegralBounds.digit,coordinates,li,h]

theorem cancel_goods (w : Good → ℝ) (A B : Finset Good) :
    val w B≤val w A ↔ val w (B\A)≤val w (A\B) := by
  have asub : A∩B⊆A := inter_subset_left
  have bsub : A∩B⊆B := inter_subset_right
  have aEq : A\(A∩B)=A\B := by
    ext x; simp only [mem_sdiff,mem_inter]; tauto
  have bEq : B\(A∩B)=B\A := by
    ext x; simp only [mem_sdiff,mem_inter]; tauto
  have fa : val w (A\B) + val w (A∩B) = val w A := by
    rw [←aEq]
    exact Finset.sum_sdiff asub
  have fb : val w (B\A) + val w (A∩B) = val w B := by
    rw [←bEq]
    exact Finset.sum_sdiff bsub
  constructor <;> intro h <;> linarith

end AllocationTheory.NineMask

namespace AllocationTheory.NineMask
open Finset
open AllocationTheory.AllInventory

def price (v : Prices) (b : Agent → ℝ) (i : Agent) (m : Nat) : ℝ :=
  val (v i) (packet m) + (if m.testBit 9 then b i else 0)

def semantic (v : Prices) (b : Agent → ℝ)
    (synthetic : Nat → Nat → Nat → Prop)
    (entry : Nat → IntegralBounds.Entry) (j : Nat) : Prop :=
  let t := entry j
  if t.priced then
    if hi : t.row < 3 then price v b ⟨t.row,hi⟩ t.right ≤ price v b ⟨t.row,hi⟩ t.left
    else False
  else synthetic t.row t.left t.right

theorem aligned_semantic (v : Prices) (b : Agent → ℝ)
    (synthetic : Nat → Nat → Nat → Prop) (entry : Nat → IntegralBounds.Entry)
    (valid : ∀ j, (entry j).priced=true → (entry j).row<3) :
    IntegralBounds.Aligned 10 1 entry (coordinates v b) (semantic v b synthetic entry) := by
  intro j hp
  have hj := valid j hp
  let i : Agent := ⟨(entry j).row,hj⟩
  simp only [semantic,hp,if_true,dif_pos hj]
  change price v b i (entry j).right ≤ price v b i (entry j).left ↔ _
  rw [← show i.val=(entry j).row from rfl, mask_value, mask_value]
  rfl

theorem eval_eq_natural (v : Prices) (b : Agent → ℝ)
    (synthetic : Nat → Nat → Nat → Prop) (entry : Nat → IntegralBounds.Entry)
    (j : Nat) (i : Agent) (l r : Nat)
    (e : entry j = ⟨i.val,l,r,true⟩) :
    eval v b synthetic entry j ↔ price v b i r ≤ price v b i l := by
  unfold eval
  simp only [e, if_true]
  rw [mask_value,mask_value]
  rfl

end AllocationTheory.NineMask
