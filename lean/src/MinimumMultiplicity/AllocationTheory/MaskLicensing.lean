import MinimumMultiplicity.AllocationTheory.TwoHighFinish
import MinimumMultiplicity.AllocationTheory.NineMask
import MinimumMultiplicity.AllocationTheory.ChartTicketCore
import MinimumMultiplicity.IntegralBounds.Clause

namespace AllocationTheory.NineMask
open AllocationTheory.AllInventory
open Finset

theorem stock_as_vector (a b c : Nat) : stock ![a,b,c]=![packet a,packet b,packet c] := by
  funext i
  fin_cases i <;> rfl

theorem stock_full (a b c : Nat)
    (ab : Disjoint (packet a) (packet b)) (ac : Disjoint (packet a) (packet c))
    (bc : Disjoint (packet b) (packet c))
    (cover : ∀ g, g∈packet a ∨ g∈packet b ∨ g∈packet c) :
    Full (stock ![a,b,c]) := by
  rw [stock_as_vector]
  exact full_three _ _ _ ab ac bc cover

theorem cancelled_price (v : Prices) (b : Agent → ℝ) (i : Agent)
    (p q l r : Nat)
    (lp : packet l=packet p\packet q) (rq : packet r=packet q\packet p)
    (bl : l.testBit 9=(p.testBit 9 && !q.testBit 9))
    (br : r.testBit 9=(q.testBit 9 && !p.testBit 9)) :
    (price v b i q≤price v b i p) ↔ (price v b i r≤price v b i l) := by
  have asub : packet p∩packet q⊆packet p := inter_subset_left
  have bsub : packet p∩packet q⊆packet q := inter_subset_right
  have aEq : packet p\(packet p∩packet q)=packet p\packet q := by
    ext x; simp only [mem_sdiff,mem_inter]; tauto
  have bEq : packet q\(packet p∩packet q)=packet q\packet p := by
    ext x; simp only [mem_sdiff,mem_inter]; tauto
  have fa : AllInventory.val (v i) (packet l) + AllInventory.val (v i) (packet p∩packet q) =
      AllInventory.val (v i) (packet p) := by
    rw [lp,←aEq]
    exact Finset.sum_sdiff asub
  have fb : AllInventory.val (v i) (packet r) + AllInventory.val (v i) (packet p∩packet q) =
      AllInventory.val (v i) (packet q) := by
    rw [rq,←bEq]
    exact Finset.sum_sdiff bsub
  unfold price
  rw [bl,br]
  cases pl : p.testBit 9 <;> cases qr : q.testBit 9 <;> simp only [pl,qr,Bool.false_and,
    Bool.true_and,Bool.not_false,Bool.not_true, Bool.and_false,Bool.and_true, Bool.false_eq_true,
    ite_false,ite_true,add_zero] <;> constructor <;> intro h <;> linarith

theorem eval_eq_uncancelled (v : Prices) (b : Agent → ℝ)
    (syn : Nat → Nat → Nat → Prop) (entry : Nat → IntegralBounds.Entry)
    (j : Nat) (i : Agent) (l r p q : Nat)
    (d : entry j = ⟨i.val,l,r,true⟩)
    (lp : packet l=packet p\packet q) (rq : packet r=packet q\packet p)
    (bl : l.testBit 9=(p.testBit 9 && !q.testBit 9))
    (br : r.testBit 9=(q.testBit 9 && !p.testBit 9)) :
    eval v b syn entry j ↔ price v b i q≤price v b i p :=
  (eval_eq_natural v b syn entry j i l r d).trans (cancelled_price v b i p q l r lp rq bl br).symm

theorem eval_eq_syn (v : Prices) (b : Agent → ℝ)
    (syn : Nat → Nat → Nat → Prop) (entry : Nat → IntegralBounds.Entry)
    (j r l q : Nat) (d : entry j = ⟨r,l,q,false⟩) :
    eval v b syn entry j ↔ syn r l q := by
  simp [eval,d]

theorem price_packet (v : Prices) (b : Agent → ℝ) (i : Agent) (m : Nat) (n : m.testBit 9=false) :
    price v b i m = AllInventory.val (v i) (packet m) := by simp [price,n]

theorem price_budget (v : Prices) (b : Agent → ℝ) (i : Agent) : price v b i 512=b i := by
  have e : packet 512=∅ := by decide
  simp [price,e, show Nat.testBit 512 9=true by rfl]

theorem price_atom (v : Prices) (b : Agent → ℝ) (i : Agent) (m : Nat) (g : Good)
    (e : packet m={g}) (n : m.testBit 9=false) : price v b i m=v i g := by
  rw [price_packet v b i m n,e]
  simp [AllInventory.val]

theorem price_zero (v : Prices) (b : Agent → ℝ) (i : Agent) : price v b i 0=0 := by
  have e : packet 0=∅ := by decide
  simp [price,e,show (0:Nat).testBit 9=false by rfl]

end AllocationTheory.NineMask

namespace AllocationTheory.NineMask
open AllocationTheory.AllInventory

theorem accepts_by_list (v : Prices) (p : Positive v) (Z : Bills) (i j : Agent)
    (ls : List (Agent × Good))
    (cover : ∀ t g, t≠j → g∈Z t → (t,g)∈ls)
    (pay : ∀ x∈ls, AllInventory.val (v i) ((Z x.1).erase x.2)
      ≤AllInventory.val (v i) (Z j)) : Accepts v i Z j := by
  apply foreign_test_acceptance v p Z i j
  intro t ht g hg
  exact pay (t,g) (cover t g ht hg)

theorem quote_guards (v : Prices) (b : Agent → ℝ) (X : Bills) (i : Agent) :
    FloorAlternate v i X (b i) → ∃ j, j≠i ∧ Qualified v b X i j := by
  rintro ⟨j,hj,h1,h2,h3⟩
  exact ⟨j,hj,h1,h2,h3⟩

end AllocationTheory.NineMask
