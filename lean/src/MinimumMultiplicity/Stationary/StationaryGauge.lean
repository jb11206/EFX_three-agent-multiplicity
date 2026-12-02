import MinimumMultiplicity.AllocationTheory.ChartStationaryOrigins
import Mathlib.Data.Fin.VecNotation
import MinimumMultiplicity.Stationary.ExactMarkedCrossed
import MinimumMultiplicity.InventoryTheorem.DoubleShadow
import MinimumMultiplicity.Stationary.StationaryStrictCrossed

namespace AllocationTheory.AllInventory.StationaryGauge
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => Agent → G → ℝ
local notation "Bills" => Agent → Finset G

def FourCross (X Y : Bills) (f : Agent) : Prop :=
  ∀ i j, i≠f → j≠f → (X i ∩ Y j).Nonempty

theorem FourCross.flip {X Y : Bills} {f : Agent} (cross : FourCross X Y f) :
    FourCross Y X f := by
  intro i j hi hj
  rw [Finset.inter_comm]
  exact cross j i hj hi

structure CrossLayout (P Q K S T : Finset G) : Prop where
  ps : (P ∩ S).Nonempty
  pt : (P ∩ T).Nonempty
  qs : (Q ∩ S).Nonempty
  qt : (Q ∩ T).Nonempty
  pWide : 2≤P.card
  qWide : 2≤Q.card
  bankWide : 2≤K.card
  Pmiss : ∀ i, (![S,T,K] : Bills) i ≠ P
  PnotS : ¬ P⊆S
  TnotQ : ¬ T⊆Q

def Named (rel : ℝ → ℝ → Prop) : Prop :=
  ∀ (v : Price) (d : Agent → ℝ) (P Q K S T : Finset G),
    QuotePair v d ![P,Q,K] ![S,T,K] →
    AttainsQuote v 0 ![P,Q,K] (d 0) →
    AttainsQuote v 2 ![P,Q,K] (d 2) →
    AttainsQuote v 1 ![S,T,K] (d 1) →
    CrossLayout P Q K S T → rel (val (v 2) K) (d 2) → False

private theorem on_first (exact : Named (k:=k) Eq)
    (strict : Named (k:=k) (fun p d => d<p))
    {v : Price} {d : Agent → ℝ} {X Y : Bills} (q : QuotePair v d X Y)
    {a b f : Agent} (ab : a≠b) (af : a≠f) (bf : b≠f)
    (stay : X f=Y f) (wide : 2≤(X f).card) (cross : FourCross X Y f)
    (ma : FloorAlternate v a X (d a)) (mb : FloorAlternate v b Y (d b))
    (mf : FloorAlternate v f X (d f)) : False := by
  let r : Equiv.Perm Agent := Equiv.ofBijective (![a,b,f]:Agent→Agent)
    ((by decide : ∀ a b f:Agent,a≠b→a≠f→b≠f→Function.Bijective (![a,b,f]:Agent→Agent))
      a b f ab af bf)
  let P := X a; let Q := X b; let K := X f
  let S := Y a; let T := Y b
  let w := rowPrice r v
  let e := d ∘ r
  have ex : reorder X r = (![P,Q,K]:Bills) := by funext i; fin_cases i <;> rfl
  have ey : reorder Y r = (![S,T,K]:Bills) := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact stay.symm
  have cof : QuotePair w e ![P,Q,K] ![S,T,K] := by
    rw [←ex,←ey]
    exact q.labelling r
  have mx : FloorAlternate w 0 (![P,Q,K]:Bills) (e 0) := by
    rw [←ex]
    exact row_alternate_relabel v r 0 X (d a) ma
  have fx : FloorAlternate w 2 (![P,Q,K]:Bills) (e 2) := by
    rw [←ex]
    exact row_alternate_relabel v r 2 X (d f) mf
  have my : FloorAlternate w 1 (![S,T,K]:Bills) (e 1) := by
    rw [←ey]
    exact row_alternate_relabel v r 1 Y (d b) mb
  have aa := quote_floor_attains w cof 0 mx
  have ff := quote_floor_attains w cof 2 fx
  have bb := quote_floor_attains w cof.flip 1 my
  have ps : (P∩S).Nonempty := cross a a af af
  have pt : (P∩T).Nonempty := cross a b af bf
  have qs : (Q∩S).Nonempty := cross b a bf af
  have qt : (Q∩T).Nonempty := cross b b bf bf
  have st : Disjoint S T := full_disjoint Y q.fullY ab
  have sk : Disjoint S K := by
    change Disjoint (Y a) (X f)
    rw [stay]
    exact full_disjoint Y q.fullY af
  have pq : Disjoint P Q := full_disjoint X q.fullX ab
  obtain ⟨g,gg⟩ := pt
  obtain ⟨h,hh⟩ := ps
  have gp := (Finset.mem_inter.mp gg).1
  have gt := (Finset.mem_inter.mp gg).2
  have hp := (Finset.mem_inter.mp hh).1
  have hs := (Finset.mem_inter.mp hh).2
  have notPS : ¬P⊆S := fun s => disjoint_left.mp st (s gp) gt
  have notTQ : ¬T⊆Q := fun s => disjoint_left.mp pq gp (s gt)
  have no : ∀ i, (![S,T,K]:Bills) i≠P := by
    intro i eq
    fin_cases i
    · exact notPS (le_of_eq eq.symm)
    · change T=P at eq
      exact disjoint_left.mp st hs (eq.symm ▸ hp)
    · change K=P at eq
      exact disjoint_left.mp sk hs (eq.symm ▸ hp)
  obtain ⟨x,hx⟩ := qs
  obtain ⟨y,hy⟩ := qt
  have pWide : 2≤P.card := by
    have ne : h≠g := fun e => disjoint_left.mp st hs (e.symm ▸ gt)
    have low : 1<P.card := Finset.one_lt_card_iff.mpr ⟨h,g,hp,gp,ne⟩
    omega
  have qWide : 2≤Q.card := by
    have ne : x≠y := fun e => disjoint_left.mp st (mem_inter.mp hx).2 (e.symm ▸ (mem_inter.mp hy).2)
    have low : 1<Q.card := Finset.one_lt_card_iff.mpr ⟨x,y,(mem_inter.mp hx).1,(mem_inter.mp hy).1,ne⟩
    omega
  have layout : CrossLayout P Q K S T :=
    ⟨⟨h,hh⟩,⟨g,gg⟩,⟨x,hx⟩,⟨y,hy⟩,pWide,qWide,wide,no,notPS,notTQ⟩
  obtain ⟨j,_,_,own,_⟩ := fx
  change e 2 ≤ val (w 2) K at own
  rcases lt_or_eq_of_le own with pos|eq
  · exact strict w e P Q K S T cof aa ff bb layout pos
  · exact exact w e P Q K S T cof aa ff bb layout eq.symm

theorem stationary_opposed_of_named (exact : Named (k:=k) Eq)
    (strict : Named (k:=k) (fun p d => d<p))
    {v : Price} {d : Agent → ℝ} {X Y : Bills} (q : QuotePair v d X Y)
    {a b f : Agent} (ab : a≠b) (af : a≠f) (bf : b≠f)
    (stay : X f=Y f) (wide : 2≤(X f).card) (cross : FourCross X Y f)
    (ma : FloorAlternate v a X (d a)) (mb : FloorAlternate v b Y (d b)) : False := by
  rcases q.matched f with mf|mf
  · exact on_first exact strict q ab af bf stay wide cross ma mb mf
  · exact on_first exact strict q.flip ab.symm bf af stay.symm (stay ▸ wide) cross.flip mb ma mf

theorem named_exact : Named (k:=k) Eq := by
  intro v d P Q K S T c a f b l ck
  exact stationary_exact_marked_crossed v d P Q K S T c a f b ck l.Pmiss l.PnotS l.TnotQ

theorem stationary_opposed_of_strict (strict : Named (k:=k) (fun p d => d<p))
    {v : Price} {d : Agent → ℝ} {X Y : Bills} (q : QuotePair v d X Y)
    {a b f : Agent} (ab : a≠b) (af : a≠f) (bf : b≠f)
    (stay : X f=Y f) (wide : 2≤(X f).card) (cross : FourCross X Y f)
    (ma : FloorAlternate v a X (d a)) (mb : FloorAlternate v b Y (d b)) : False :=
  stationary_opposed_of_named named_exact strict q ab af bf stay wide cross ma mb

theorem FourCross.receipt_absent {X Y : Bills} {f : Agent} (cross : FourCross X Y f)
    (fullY : Full Y) {i : Agent} (hi : i≠f) (j : Agent) : X i≠Y j := by
  have other : ∃ t : Agent, t≠j ∧ t≠f :=
    (by decide : ∀ j f : Agent, ∃ t : Agent, t≠j ∧ t≠f) j f
  obtain ⟨t,tj,tf⟩ := other
  obtain ⟨g,gg⟩ := cross i t hi tf
  intro eq
  exact disjoint_left.mp (full_disjoint Y fullY tj.symm) (eq ▸ (mem_inter.mp gg).1)
    (mem_inter.mp gg).2

theorem stationary_cross_exit_of_strict (strict : Named (k:=k) (fun p d => d<p))
    {v : Price} {d : Agent → ℝ} {X Y : Bills} (q : QuotePair v d X Y)
    (ne : X≠Y) (f : Agent) (stay : X f=Y f)
    (wideX : ∀ i,2≤(X i).card) (wideY : ∀ i,2≤(Y i).card)
    (cross : FourCross X Y f) : False := by
  obtain ⟨a,b,ab,af,bf⟩ := (by decide : ∀ f : Agent, ∃ a b : Agent, a≠b ∧ a≠f ∧ b≠f) f
  rcases q.matched a with maX|maY <;> rcases q.matched b with mbX|mbY
  · exact two_unique_attainments_impossible q ne a b ab wideX
      (cross.receipt_absent q.fullY af) (cross.receipt_absent q.fullY bf) maX mbX
  · exact stationary_opposed_of_strict strict q ab af bf stay (wideX f) cross maX mbY
  · exact stationary_opposed_of_strict strict q ab.symm bf af stay (wideX f) cross mbX maY
  · exact two_unique_attainments_impossible q.flip ne.symm a b ab wideY
      (cross.flip.receipt_absent q.fullX af) (cross.flip.receipt_absent q.fullX bf) maY mbY

theorem named_strict : Named (k:=k) (fun p d => d<p) := by
  intro v d P Q K S T c a f b l ck
  exact stationary_strict_marked_crossed v d P Q K S T c a f b ck
    l.Pmiss l.PnotS l.TnotQ l.qWide l.bankWide

theorem stationary_cross_exit
    {v : Price} {d : Agent → ℝ} {X Y : Bills} (q : QuotePair v d X Y)
    (ne : X≠Y) (f : Agent) (stay : X f=Y f)
    (wideX : ∀ i,2≤(X i).card) (wideY : ∀ i,2≤(Y i).card)
    (cross : FourCross X Y f) : False :=
  stationary_cross_exit_of_strict named_strict q ne f stay wideX wideY cross

end AllocationTheory.AllInventory.StationaryGauge
