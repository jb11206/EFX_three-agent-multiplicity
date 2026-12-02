import MinimumMultiplicity.AllocationTheory.TranspositionDonation

namespace AllocationTheory.Transposition
open Finset AllocationTheory.AllInventory
open AllocationTheory.CrossingScalar (cash Cross Pays exchangeStart)
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

structure IsLeastAtom (w : G → ℝ) (P : Finset G) (g : G) : Prop where
  mem : g∈P
  least : ∀ x∈P, w g≤w x

theorem leastAtom_exists (w : G → ℝ) (P : Finset G) (ne : P.Nonempty) :
    ∃ g, IsLeastAtom w P g := by
  obtain ⟨g,hg,least⟩ := exists_min_image P w ne
  exact ⟨g,hg,least⟩

theorem IsLeastAtom.head_le {w : G → ℝ} {P : Finset G} {g : G}
    (h : IsLeastAtom w P g) (x : G) (xp : x∈P) :
    val w (P.erase x)≤val w (P.erase g) := by
  linarith [val_erase w x P xp,val_erase w g P h.mem,h.least x xp]

private theorem nonempty_erase {P : Finset G} (w : 1<P.card) {g : G} (gp : g∈P) :
    (P.erase g).Nonempty := by
  apply card_pos.mp
  rw [card_erase_of_mem gp]
  omega

private theorem enlarged_head {w : G → ℝ} {S : Finset G} {g : G}
    (gg : g∉S) {H : ℝ} (old : val w S≤H)
    (tail : ∀ t∈S, val w (S.erase t)+w g≤H) :
    ∀ z∈insert g S, val w ((insert g S).erase z)≤H := by
  intro z hz
  rcases mem_insert.mp hz with e | sz
  · subst z
    simpa [gg] using old
  · have zy : z≠g := fun e => gg (e ▸ sz)
    have er : (insert g S).erase z=insert g (S.erase z) := by
      ext y
      by_cases e : y=g
      · subst y; simp [zy,Ne.symm zy]
      · simp [e,zy,Ne.symm zy]
    rw [er,val_insert w g (S.erase z) (fun x => gg (mem_of_mem_erase x)),add_comm]
    exact tail z sz

theorem Family.leading_crossing_start {v : Price} {S P Q : Finset G} (f : Family v S P Q)
    (p : Positive v) (wideS : 1<S.card) (wideP : 1<P.card)
    (refuse : ¬ Accepts v 1 ![S,P,Q] 0)
    {b : ℝ} (quote : RowPotential v 2 b) (sq : val (v 2) S≤b) (bq : b≤val (v 2) Q)
    (u : G) (up : IsLeastAtom (v 1) P u)
    (lead : ∀ g∈Q, val (v 1) (Q.erase g)≤val (v 1) (P.erase u)) :
    let H := val (v 1) (P.erase u)
    (∀ g∈S, val (v 1) (S.erase g)≤H) ∧
    H+H<val (v 1) (S∪P) ∧
    ∃ D E, Cross S P D E ∧ H<val (v 1) D ∧ H<val (v 1) E := by
  dsimp only
  let w := v 1
  let H := val w (P.erase u)
  have sshort : val w S<H := by
    by_contra! notshort
    apply refuse
    intro i g mg
    fin_cases i
    · exact val_erase_le _ (fun x => (p 1 x).le) g _ mg
    · exact (up.head_le g mg).trans notshort
    · exact (lead g mg).trans notshort
  obtain ⟨t,ts⟩ := leastAtom_exists w S f.sN
  have uS : u∉S := fun us => disjoint_left.mp f.cut.fd us up.mem
  have wpu := nonempty_erase wideP up.mem
  have wst := nonempty_erase wideS ts.mem
  have debt : H<val w (S.erase t)+w u := by
    by_contra! nd
    apply f.donor_refuses p quote sq bq u up.mem wpu
    intro i g mg
    fin_cases i
    · exact enlarged_head uS sshort.le (fun x xs => (add_le_add (ts.head_le x xs) (le_refl (w u))).trans nd) g mg
    · exact val_erase_le _ (fun x => (p 1 x).le) g _ mg
    · exact lead g mg
  have hs : ∀ g∈S, val w (S.erase g)≤H :=
    fun g hg => (val_erase_le _ (fun x => (p 1 x).le) g _ hg).trans sshort.le
  have sprice := val_erase w t S ts.mem
  have pprice := val_erase w u P up.mem
  have total := val_union w S P f.cut.fd
  have cash2 : H+H<val w (S∪P) := by
    change val w P=w u+H at pprice
    linarith [p 1 t]
  have right : H < cash w (P.erase u) + w t := by
    change H<H+w t
    linarith [p 1 t]
  have left : H<cash w (S.erase t)+w u := debt
  obtain ⟨D,E,c,d,e⟩ := exchangeStart w S P f.cut.fd t u ts.mem up.mem wst wpu H left right
  exact ⟨hs,cash2,D,E,c,d,e⟩

theorem price_spectator_le_min {v : Price} {S P Q : Finset G}
    (p : Positive v) (i : Agent)
    (one : Accepts v i ![S,P,Q] 1) (two : Accepts v i ![S,P,Q] 2)
    (no : ¬ Accepts v i ![S,P,Q] 0) :
    val (v i) S≤min (val (v i) P) (val (v i) Q) := by
  by_contra! h
  apply no
  intro j g hg
  fin_cases j
  · exact val_erase_le _ (fun x => (p i x).le) g _ hg
  · exact (le_min (one 1 g hg) (two 1 g hg)).trans h.le
  · exact (le_min (one 2 g hg) (two 2 g hg)).trans h.le

end AllocationTheory.Transposition
