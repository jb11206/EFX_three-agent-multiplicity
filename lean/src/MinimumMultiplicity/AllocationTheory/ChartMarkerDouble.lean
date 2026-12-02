import MinimumMultiplicity.AllocationTheory.ChartDoubleFloor

namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

def DividingFee (v : Price) (X : Bills) (i j o : Agent) : Prop :=
  (∀ t∈X i,val (v j) ((X i).erase t)≤val (v j) (X o)) ∨
  ∃ D⊆X j,D.Nonempty ∧ D≠X j ∧ ∀ t∈X i,val (v j) ((X i).erase t)≤val (v j) D

private theorem raw_from_dividing_fee (v : Price) {b : Agent → ℝ}
    {X Y : Bills} (c : QuotePair v b X Y) (i j o : Agent)
    (ij : i≠j) (io : i≠o) (jo : j≠o)
    (move : X i≠Y i) (hi : b i<val (v i) (X i))
    (offer : DividingFee v X i j o) :
    ∃ D E : Finset G, FloorTrim.Cut univ (X i) D E ∧ D.Nonempty ∧ E.Nonempty ∧
      ∀ t∈X i,val (v j) ((X i).erase t)≤min (val (v j) D) (val (v j) E) := by
  let F := X i
  have nX := nonempty_receipts v c.pos X c.fullX c.fairX
  rcases offer with unpaid | ⟨D,subJ,dn,proper,fee⟩
  · exact ⟨X j,X o,full_named_cut X c.fullX i j o ij io jo,nX j,nX o,fun t ht =>
      le_min (c.fairX j i t ht) (unpaid t ht)⟩
  · let P : Finset G := univ\F
    let E := P\D
    have dP : D⊆P := fun t td => mem_sdiff.mpr ⟨mem_univ _,fun tf =>
      disjoint_left.mp (full_disjoint X c.fullX ij) tf (subJ td)⟩
    have joint : D∪E=P := union_sdiff_of_subset dP
    have dd : Disjoint D E := disjoint_left.mpr (fun x dx ex => (mem_sdiff.mp ex).2 dx)
    have c0 : FloorTrim.Cut univ F D E := crossing_cut_full F D E dd joint
    have subO : X o⊆E := by
      intro q hq
      have nF := full_disjoint X c.fullX io
      have nJ := full_disjoint X c.fullX jo
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun h => disjoint_left.mp nF h hq⟩,
        fun h => disjoint_left.mp nJ (subJ h) hq⟩
    have en : E.Nonempty := (nX o).mono subO
    by_cases enough : ∀ t∈F,val (v j) (F.erase t)≤val (v j) E
    · exact ⟨D,E,c0,dn,en,fun t ht=>le_min (fee t ht) (enough t ht)⟩
    · push Not at enough
      obtain ⟨t,tf,fail⟩ := enough
      have cost : val (v j) E<val (v j) D := fail.trans_le (fee t tf)
      let Z := namedCut i j o F D E
      have zs := namedCut_rows i j o ij io jo F D E
      have zi : Z i=F := zs.1
      have zj : Z j=D := zs.2.1
      have zo : Z o=E := zs.2.2
      have zf : Full Z := namedCut_full i j o ij io jo F D E c0
      have accJ : Accepts v j Z j := by
        apply foreign_test_acceptance v c.pos Z j j
        intro a an q hq
        by_cases ai : a=i
        · subst a
          rw [zi,zj]
          exact fee q (show q∈F from zi ▸ hq)
        · have ao := only_third i j o a ij io jo ai an
          subst a
          rw [zo,zj]
          exact (val_erase_le (v j) (fun u=>(c.pos j u).le) q E (zo ▸ hq)).trans cost.le
      have accO : Accepts v o Z o := by
        have gain : val (v o) (X o)≤val (v o) E :=
          val_mono (v o) (fun u=>(c.pos o u).le) subO
        apply foreign_test_acceptance v c.pos Z o o
        intro a an q hq
        by_cases ai : a=i
        · subst a
          rw [zi,zo]
          exact (c.fairX o i q (show q∈F from zi ▸ hq)).trans gain
        · have aj := only_third i o j a io ij jo.symm ai an
          subst a
          have qd : q∈D := zj ▸ hq
          rw [zj,zo]
          exact (val_mono (v o) (fun u=>(c.pos o u).le) (erase_subset_erase q subJ)).trans
            ((c.fairX o j q (subJ qd)).trans gain)
      have noX : Z≠X := fun e => proper (zj.symm.trans (congrFun e j))
      have noY : Z≠Y := fun e => move (zi.symm.trans (congrFun e i))
      exact False.elim (no_strict_bank_other v c i Z zf noX noY (by rwa [zi]) (by
        intro a ne
        by_cases aj : a=j
        · subst a;exact accJ
        · have ao := only_third i j o a ij io jo ne aj
          subst a;exact accO))

theorem strict_unique_bank_with_outside_subpacket_fees (v : Price) {b : Agent → ℝ}
    {X Y : Bills} (c : QuotePair v b X Y) (i j o : Agent)
    (ij : i≠j) (io : i≠o) (jo : j≠o)
    (move : X i≠Y i) (hi : b i<val (v i) (X i))
    (payJ : DividingFee v X i j o) (payO : DividingFee v X i o j) : False := by
  obtain ⟨D,E,d,dp,ep,l⟩ :=
    raw_from_dividing_fee v c i j o ij io jo move hi payJ
  obtain ⟨L,R,s,lp,rp,r⟩ :=
    raw_from_dividing_fee v c i o j io ij jo.symm move hi payO
  exact strict_bank_double_floor v c i j o ij io jo (X i) D E L R hi d s dp ep lp rp l r
    (Or.inr move.symm)

theorem atom_to_dividing_fee (v : Price) (pos : Positive v) (X : Bills) (full : Full X)
    (i j o : Agent) (ij : i≠j) (io : i≠o) (jo : j≠o)
    (wide : 2≤(X j).card) (g : G) (outside : g∉X i)
    (pays : ∀ t∈X i,val (v j) ((X i).erase t)≤v j g) : DividingFee v X i j o := by
  by_cases own : g∈X j
  · refine Or.inr ⟨{g},singleton_subset_iff.mpr own,singleton_nonempty g,?_,?_⟩
    · intro eq
      rw [←eq,card_singleton] at wide
      omega
    · intro t tk
      simpa [val] using pays t tk
  · have other : g∈X o := by
      obtain ⟨a,ga,_⟩ := full.2 g (mem_univ _)
      have a0 : a≠i := fun e => outside (e ▸ ga)
      have a1 : a≠j := fun e => own (e ▸ ga)
      exact only_third i j o a ij io jo a0 a1 ▸ ga
    have sub : ({g}:Finset G)⊆X o := singleton_subset_iff.mpr other
    have level : v j g≤val (v j) (X o) := by
      simpa [val] using val_mono (v j) (fun u=>(pos j u).le) sub
    exact Or.inl (fun t tt => (pays t tt).trans level)

theorem strict_unique_bank_with_outside_head_paying_atoms (v : Price) {b : Agent → ℝ}
    {X Y : Bills} (c : QuotePair v b X Y) (i j o : Agent)
    (ij : i≠j) (io : i≠o) (jo : j≠o)
    (move : X i≠Y i) (hi : b i<val (v i) (X i))
    (wideJ : 2≤(X j).card) (wideO : 2≤(X o).card)
    (g h : G) (awayG : g∉X i) (awayH : h∉X i)
    (payG : ∀ t∈X i,val (v j) ((X i).erase t)≤v j g)
    (payH : ∀ t∈X i,val (v o) ((X i).erase t)≤v o h) : False :=
  strict_unique_bank_with_outside_subpacket_fees v c i j o ij io jo move hi
    (atom_to_dividing_fee v c.pos X c.fullX i j o ij io jo wideJ g awayG payG)
    (atom_to_dividing_fee v c.pos X c.fullX i o j io ij jo.symm wideO h awayH payH)

end AllocationTheory.AllInventory
