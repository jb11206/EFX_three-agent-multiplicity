import MinimumMultiplicity.AllocationTheory.RowPotentialPermute
import MinimumMultiplicity.AllocationTheory.TwoRowCompletion
import MinimumMultiplicity.AllocationTheory.TwoAllInventory
import MinimumMultiplicity.AllocationTheory.StationarySwitch

namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

theorem row_zero_is_maximal (v : Price) (b : ℝ) :
    RowPotential v 0 b ↔ MaximalPotential v b := by
  have he : rowPrice (Equiv.swap 0 0) v=v := by
    funext a g
    change v (Equiv.swap 0 0 a) g=v a g
    simp
  unfold RowPotential
  rw [he]

private theorem label_order (i j o : Agent)
    (ij : i≠j) (io : i≠o) (jo : j≠o) :
    Function.Bijective (![i,j,o] : Agent → Agent) := by
  apply Finite.injective_iff_bijective.mp
  intro a b h
  fin_cases a <;> fin_cases b <;> try rfl
  · exact False.elim (ij h)
  · exact False.elim (io h)
  · exact False.elim (ij h.symm)
  · exact False.elim (jo h)
  · exact False.elim (io h.symm)
  · exact False.elim (jo h.symm)

theorem row_one_outsider_price_cap (v : Price) (pos : Positive v)
    (i j o : Agent) (ij : i≠j) (io : i≠o) (jo : j≠o)
    (X : Bills) (full : Full X)
    {b : ℝ} (max : RowPotential v i b)
    (observer : Accepts v o X o) :
    val (v i) (X i)≤b ∨ val (v i) (X j)≤b := by
  let r : Equiv.Perm Agent := Equiv.ofBijective ![i,j,o] (label_order i j o ij io jo)
  have ri : r 0=i := rfl
  let w := rowPrice r v
  have wp : Positive w := fun a g => pos (r a) g
  have home : RowPotential w 0 b :=
    (row_potential_reprice v r 0 b).mpr (by simpa only [ri] using max)
  have wm := (row_zero_is_maximal w b).mp home
  have shape : (![X i,X j,X o]:Bills)=reorder X r := by
    funext a
    fin_cases a <;> rfl
  have full' : Full (![X i,X j,X o]:Bills) := by
    rw [shape]
    exact full_reorder X full r
  have ac : Accepts w 2 ![X i,X j,X o] 2 := by
    rw [shape]
    change Accepts v (r 2) (reorder X r) 2
    exact (accepts_reorder v (r 2) X r 2).mpr observer
  exact strict_potential_cap w wp wm (X i) (X j) (X o) full' 2 (Or.inr rfl) ac

theorem foreign_head_below_row_potential (v : Price) (pos : Positive v)
    (i j o : Agent) (ij : i≠j) (io : i≠o) (jo : j≠o)
    (X : Bills) (full : Full X) (fair : EFX v X)
    {b : ℝ} (max : RowPotential v i b)
    (g : G) (hg : g∈X j) :
    val (v i) ((X j).erase g)≤b := by
  rcases row_one_outsider_price_cap v pos i j o ij io jo X full max (fair o) with hi | hj
  · exact (fair i j g hg).trans hi
  · exact (val_erase_le (v i) (fun t => (pos i t).le) g (X j) hg).trans hj

theorem complete_preserving_outsiders_zero (v : Price) (pos : Positive v)
    {b : ℝ} (max : RowPotential v 0 b) (Z : Bills)
    (above : b<val (v 0) (Z 0))
    (disj : ∀ a c : Agent, a≠c → Disjoint (Z a) (Z c))
    (nonempty : ∀ a : Agent, a≠0 → (Z a).Nonempty)
    (outs : ∀ a : Agent, a≠0 → Accepts v a Z a) :
    ∃ Y : Bills, Full Y ∧ EFX v Y ∧ Y 0=Z 0 ∧
      ∀ a : Agent, a≠0 → val (v a) (Z a)≤val (v a) (Y a) := by
  classical
  let T := Z 0
  let W : Finset G := univ\T
  have sub (a : Agent) (an : a≠0) : Z a⊆W := by
    intro g hg
    exact mem_sdiff.mpr ⟨mem_univ _,fun ht => disjoint_left.mp (disj a 0 an) hg ht⟩
  have p1 (x : G) : 0≤v 1 x := (pos 1 x).le
  have p2 (x : G) : 0≤v 2 x := (pos 2 x).le
  obtain ⟨P,ps,_,_,aboveP,aboveQ,pq,qp⟩ :=
    TwoRow.complete (v 1) (v 2) p1 p2 W (Z 1) (Z 2)
      (sub 1 (by decide)) (sub 2 (by decide)) (disj 1 2 (by decide))
      (nonempty 1 (by decide)) (nonempty 2 (by decide)) (outs 1 (by decide) 2) (outs 2 (by decide) 1)
  let Q := W\P
  have dp : Disjoint T P := disjoint_left.mpr (fun x ht hp => (mem_sdiff.mp (ps hp)).2 ht)
  have dq : Disjoint T Q := disjoint_left.mpr (fun x ht hq =>
    (mem_sdiff.mp (mem_sdiff.mp hq).1).2 ht)
  have pp : Disjoint P Q := disjoint_left.mpr (fun _ hp hq => (mem_sdiff.mp hq).2 hp)
  have full : Full (![T,P,Q] : Bills) := by
    refine full_three T P Q dp dq pp ?_
    intro g
    by_cases h : g∈T
    · exact Or.inl h
    · by_cases go : g∈P
      · exact Or.inr (Or.inl go)
      · exact Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,h⟩,go⟩))
  have paidP : Accepts v 1 ![T,P,Q] 1 := by
    intro j g hg
    fin_cases j
    · exact (outs 1 (by decide) 0 g hg).trans aboveP
    · exact val_erase_le (v 1) p1 _ _ hg
    · exact pq g hg
  have paidQ : Accepts v 2 ![T,P,Q] 2 := by
    intro j g hg
    fin_cases j
    · exact (outs 2 (by decide) 0 g hg).trans aboveQ
    · exact qp g hg
    · exact val_erase_le (v 2) p2 _ _ hg
  have ext : ∀ a≠0, Accepts v a ![T,P,Q] a := by
    intro a ne
    fin_cases a
    · exact False.elim (ne rfl)
    · exact paidP
    · exact paidQ
  refine ⟨![T,P,Q],full,strict_receipt v pos 0 max ![T,P,Q] full ext above,rfl,?_⟩
  intro a ne
  fin_cases a
  · exact False.elim (ne rfl)
  · exact aboveP
  · exact aboveQ

theorem complete_preserving_outsiders (v : Price) (pos : Positive v)
    (i : Agent) {b : ℝ} (max : RowPotential v i b) (Z : Bills)
    (above : b<val (v i) (Z i))
    (disj : ∀ a c : Agent, a≠c → Disjoint (Z a) (Z c))
    (nonempty : ∀ a : Agent, a≠i → (Z a).Nonempty)
    (outs : ∀ a : Agent, a≠i → Accepts v a Z a) :
    ∃ Y : Bills, Full Y ∧ EFX v Y ∧ Y i=Z i ∧
      ∀ a : Agent, a≠i → val (v a) (Z a)≤val (v a) (Y a) := by
  let r : Equiv.Perm Agent := Equiv.swap 0 i
  have ri : r 0=i := Equiv.swap_apply_left ..
  let w := rowPrice r v
  let Z' := reorder Z r
  have wp : Positive w := fun a g => pos (r a) g
  have wm : RowPotential w 0 b :=
    (row_potential_reprice v r 0 b).mpr (by simpa only [ri] using max)
  have above' : b<val (w 0) (Z' 0) := by simpa [w,Z',rowPrice,reorder,ri] using above
  have disj' : ∀ a c : Agent, a≠c → Disjoint (Z' a) (Z' c) := by
    intro a c ne
    exact disj (r a) (r c) (fun q => ne (r.injective q))
  have ne (a : Agent) (an : a≠0) : r a≠i :=
    fun e => an (r.injective (e.trans ri.symm))
  have nonempty' : ∀ a : Agent, a≠0 → (Z' a).Nonempty :=
    fun a an => nonempty (r a) (ne a an)
  have outs' : ∀ a : Agent, a≠0 → Accepts w a Z' a := by
    intro a an
    change Accepts v (r a) (reorder Z r) a
    exact (accepts_reorder v (r a) Z r a).mpr (outs (r a) (ne a an))
  obtain ⟨Y,yf,ye,yi,yp⟩ :=
    complete_preserving_outsiders_zero w wp wm Z' above' disj' nonempty' outs'
  have inverse : r.symm i=0 := by rw [←ri,Equiv.symm_apply_apply]
  refine ⟨reorder Y r.symm,full_reorder Y yf r.symm,fair_back v r ye,?_,?_⟩
  · simpa [Z',reorder,inverse,ri] using yi
  · intro a an
    have m : r.symm a≠0 := by
      intro q
      apply an
      rw [←ri,←q,Equiv.apply_symm_apply]
    have better := yp (r.symm a) m
    simpa [w,Z',rowPrice,reorder] using better

theorem fresh_own_head_below_row_potential (v : Price) (pos : Positive v)
    (i : Agent) (W X : Bills) (full : Full W) (fair : EFX v W)
    {b : ℝ} (max : RowPotential v i b) (g : G) (hg : g∈W i)
    (fresh : (W i).erase g≠X i)
    (cover : ∀ Y : Bills, Full Y → EFX v Y → Y=W ∨ Y=X) :
    val (v i) ((W i).erase g)≤b := by
  classical
  by_contra! hi
  let Z : Bills := fun j => if j=i then (W i).erase g else W j
  have zi : Z i=(W i).erase g := by simp [Z]
  have zsub (j : Agent) : Z j⊆W j := by
    by_cases h : j=i
    · subst j; simpa [Z] using erase_subset g (W i)
    · simp [Z,h]
  have d : ∀ a c : Agent, a≠c → Disjoint (Z a) (Z c) := by
    intro a c ne
    exact (full_disjoint W full ne).mono (zsub a) (zsub c)
  have nn (a : Agent) (an : a≠i) : (Z a).Nonempty := by
    simpa [Z,an] using nonempty_receipts v pos W full fair a
  have out (a : Agent) (an : a≠i) : Accepts v a Z a := by
    intro t z hz
    have hs : (Z t).erase z⊆(W t).erase z := by
      intro x hx
      exact mem_erase.mpr ⟨(mem_erase.mp hx).1,zsub t (mem_erase.mp hx).2⟩
    have p := (val_mono (v a) (fun x => (pos a x).le) hs).trans (fair a t z (zsub t hz))
    simpa [Z,an] using p
  obtain ⟨Y,yf,ye,ySeat,_⟩ :=
    complete_preserving_outsiders v pos i max Z (by simpa only [zi] using hi) d nn out
  have real : Y i=(W i).erase g := ySeat.trans zi
  rcases cover Y yf ye with eq | eq
  · have old : g∈(W i).erase g := by
      rw [eq] at real
      exact real ▸ hg
    exact (mem_erase.mp old).1 rfl
  · rw [eq] at real
    exact fresh real.symm

theorem fresh_atom_below_row_potential (v : Price) (pos : Positive v)
    (i : Agent) {b : ℝ} (max : RowPotential v i b)
    (g : G) (outside : ∀ X : Bills, Full X → EFX v X → X i≠{g}) :
    v i g≤b := by
  classical
  by_contra! hi
  have card : 1<(univ.erase g : Finset G).card := by
    rw [card_erase_of_mem (mem_univ g)]
    simp
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp card
  let r : Equiv.Perm Agent := Equiv.swap 0 i
  have ri : r 0=i := Equiv.swap_apply_left ..
  let w := rowPrice r v
  have wp : Positive w := fun a t => pos (r a) t
  have wm : RowPotential w 0 b :=
    (row_potential_reprice v r 0 b).mpr (by simpa only [ri] using max)
  let Z : Bills := ![{g},{x},{y}]
  have above : b<val (w 0) (Z 0) := by
    change b<val (v (r 0)) {g}
    simpa [val,ri] using hi
  have gx : g≠x := (mem_erase.mp hx).1.symm
  have gy : g≠y := (mem_erase.mp hy).1.symm
  have disj : ∀ a c : Agent, a≠c → Disjoint (Z a) (Z c) := by
    intro a c ne
    fin_cases a <;> fin_cases c <;> simp [Z,gx,gx.symm,gy,gy.symm,xy,xy.symm] at *
  have nonempty : ∀ a : Agent, a≠0 → (Z a).Nonempty := by
    intro a _
    fin_cases a <;> simp [Z]
  have outs : ∀ a : Agent, a≠0 → Accepts w a Z a := by
    intro a _ c t ht
    have right : 0≤val (w a) (Z a) := val_nonneg _ (fun g0 => (wp a g0).le) _
    have left : val (w a) ((Z c).erase t)=0 := by
      fin_cases c
      · have ht' : t=g := mem_singleton.mp ht
        subst t; simp [Z]
      · have ht' : t=x := mem_singleton.mp ht
        subst t; simp [Z]
      · have ht' : t=y := mem_singleton.mp ht
        subst t; simp [Z]
    rw [left]
    exact right
  obtain ⟨Y,yf,ye,ys,_⟩ := complete_preserving_outsiders_zero w wp wm Z above disj nonempty outs
  have backf := full_reorder Y yf r.symm
  have backe := fair_back v r ye
  have inv : r.symm i=0 := by rw [←ri,Equiv.symm_apply_apply]
  apply outside (reorder Y r.symm) backf backe
  simpa [Z,reorder,inv] using ys

theorem original_head_strict (v : Price) (pos : Positive v)
    (X : Bills) (full : Full X) (fair : EFX v X)
    (i j : Agent) (ij : i≠j) (gen : DistinctRow (v i))
    (g : G) (hg : g∈X j) :
    val (v i) ((X j).erase g)<val (v i) (X i) := by
  have ne : (X j).erase g≠X i := by
    intro eq
    obtain ⟨x,hx⟩ := nonempty_receipts v pos X full fair i
    have hx' : x∈(X j).erase g := eq ▸ hx
    exact disjoint_left.mp (full_disjoint X full ij) hx (mem_erase.mp hx').2
  exact lt_of_le_of_ne (fair i j g hg) (fun h => ne (gen h))

theorem finish_paid_outside_swap (v : Price) (pos : Positive v)
    (i j o : Agent) (ij : i≠j) (io : i≠o) (jo : j≠o)
    (X Z : Bills) (xf : Full X) (xe : EFX v X) (zf : Full Z)
    {b : ℝ} (max : RowPotential v i b) (hi : b<val (v i) (X i))
    (g h : G) (hg : g∈X j) (hh : h∈X o)
    (stay : Z i=X i) (left : Z j=insert h ((X j).erase g))
    (right : Z o=insert g ((X o).erase h))
    (pj : v j g≤v j h) (po : v o h≤v o g) :
    EFX v Z := by
  let r : Equiv.Perm Agent := Equiv.ofBijective ![i,j,o] (label_order i j o ij io jo)
  have all (u : Agent) : u=i ∨ u=j ∨ u=o := by
    obtain ⟨q,hq⟩ := r.surjective u
    fin_cases q
    · exact Or.inl hq.symm
    · exact Or.inr (Or.inl hq.symm)
    · exact Or.inr (Or.inr hq.symm)
  have ng : g∉X o := fun x => disjoint_left.mp (full_disjoint X xf jo) hg x
  have nh : h∉X j := fun x => disjoint_left.mp (full_disjoint X xf jo) x hh
  have decompL : insert g ((X j).erase g)=X j := insert_erase hg
  have decompR : insert h ((X o).erase h)=X o := insert_erase hh
  have growsL : val (v j) (X j)≤val (v j) (Z j) := by
    have eq := val_erase (v j) g (X j) hg
    rw [left,val_insert _ _ _ (fun z => nh (mem_erase.mp z).2)]
    linarith
  have growsR : val (v o) (X o)≤val (v o) (Z o) := by
    have eq := val_erase (v o) h (X o) hh
    rw [right,val_insert _ _ _ (fun z => ng (mem_erase.mp z).2)]
    linarith
  have accL : Accepts v j Z j := by
    intro a t mem
    rcases all a with e | e | e
    · subst a
      rw [stay] at mem ⊢
      exact (xe j i t mem).trans growsL
    · subst a
      exact val_erase_le (v j) (fun u => (pos j u).le) _ _ mem
    · subst a
      rw [right] at mem ⊢
      obtain ⟨q,hq,fee⟩ := StationarySwitch.insert_head_mono (v j)
        (T:=(X o).erase h) (p:=h) (q:=g) (by simp) (fun z => ng (mem_erase.mp z).2) pj t mem
      rw [decompR] at hq fee
      exact fee.trans ((xe j o q hq).trans growsL)
  have accR : Accepts v o Z o := by
    intro a t mem
    rcases all a with e | e | e
    · subst a
      rw [stay] at mem ⊢
      exact (xe o i t mem).trans growsR
    · subst a
      rw [left] at mem ⊢
      obtain ⟨q,hq,fee⟩ := StationarySwitch.insert_head_mono (v o)
        (T:=(X j).erase g) (p:=g) (q:=h) (by simp) (fun z => nh (mem_erase.mp z).2) po t mem
      rw [decompL] at hq fee
      exact fee.trans ((xe o j q hq).trans growsR)
    · subst a
      exact val_erase_le (v o) (fun u => (pos o u).le) _ _ mem
  apply strict_receipt v pos i max Z zf _ (by simpa only [stay] using hi)
  intro a ne
  rcases all a with e | e | e
  · exact False.elim (ne e)
  · simpa only [e] using accL
  · simpa only [e] using accR

end AllocationTheory.AllInventory
