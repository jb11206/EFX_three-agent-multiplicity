import MinimumMultiplicity.AllocationTheory.RowPotentialTools

namespace AllocationTheory.StationarySwitch
open Finset
open AllocationTheory.AllInventory

variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

def first (K R : Finset G) (h p q : G) : Bills :=
  ![K,insert p {h},insert q R]

def second (K R : Finset G) (h p q : G) : Bills :=
  ![K,insert p R,insert q {h}]

theorem insert_head_mono (w : G → ℝ) {T : Finset G} {p q : G}
    (pn : p∉T) (qn : q∉T) (pq : w q≤w p) :
    ∀ x∈insert q T, ∃ y∈insert p T,
      val w ((insert q T).erase x) ≤ val w ((insert p T).erase y) := by
  intro x hx
  rcases mem_insert.mp hx with rfl | xt
  · exact ⟨p, mem_insert_self _ _, by simp [pn, qn]⟩
  · have xq : x≠q := fun e => qn (e ▸ xt)
    have xp : x≠p := fun e => pn (e ▸ xt)
    refine ⟨x, mem_insert_of_mem xt, ?_⟩
    rw [erase_insert_of_ne xq.symm, erase_insert_of_ne xp.symm,
      val_insert _ _ _ (fun h => qn (mem_of_mem_erase h)),
      val_insert _ _ _ (fun h => pn (mem_of_mem_erase h))]
    linarith

theorem wide_offer (v : Price) (hn : ∀ g, 0≤v 0 g)
    (K R : Finset G) (h p q : G) (pr : p∉R) (qr : q∉R)
    (ph : p≠h) (qh : q≠h) (pq : v 0 q≤v 0 p)
    (old : Accepts v 0 (first K R h p q) 2) :
    Accepts v 0 (second K R h p q) 1 := by
  have cmp : val (v 0) (insert q R)≤val (v 0) (insert p R) := by
    rw [val_insert _ _ _ qr,val_insert _ _ _ pr]
    linarith
  intro j x hx
  fin_cases j
  · exact (old 0 x hx).trans cmp
  · exact val_erase_le (v 0) hn _ _ hx
  · obtain ⟨y,hy,hh⟩ := insert_head_mono (v 0)
      (T := ({h} : Finset G)) (by simpa using ph) (by simpa using qh) pq x hx
    exact hh.trans ((old 1 y hy).trans cmp)

theorem short_offer (v : Price) (hn : ∀ g, 0≤v 0 g)
    (K R : Finset G) (h p q : G) (pr : p∉R) (qr : q∉R)
    (ph : p≠h) (qh : q≠h) (pq : v 0 q≤v 0 p)
    (old : Accepts v 0 (second K R h p q) 2) :
    Accepts v 0 (first K R h p q) 1 := by
  have cmp : val (v 0) (insert q ({h} : Finset G))≤val (v 0) (insert p ({h} : Finset G)) := by
    rw [val_insert _ _ _ (by simpa using qh), val_insert _ _ _ (by simpa using ph)]
    linarith
  intro j x hx
  fin_cases j
  · exact (old 0 x hx).trans cmp
  · exact val_erase_le (v 0) hn _ _ hx
  · obtain ⟨y,hy,hh⟩ := insert_head_mono (v 0) pr qr pq x hx
    exact hh.trans ((old 1 y hy).trans cmp)

theorem no_wide_C_quote_if_strict (v : Price) (hn : ∀ g, 0≤v 0 g) {b : ℝ}
    (m : RowPotential v 0 b) (K R : Finset G) (h p q : G) (pr : p∉R) (qr : q∉R)
    (ph : p≠h) (qh : q≠h) (pq : v 0 q<v 0 p)
    (fy : Full (second K R h p q)) (ey : EFX v (second K R h p q))
    (above : b<val (v 0) K) (cq : b≤val (v 0) (insert q R))
    (old : Accepts v 0 (first K R h p q) 2) : False := by
  have cmp : val (v 0) (insert q R)<val (v 0) (insert p R) := by
    rw [val_insert _ _ _ qr, val_insert _ _ _ pr]
    linarith
  have bound := row_potential_ge_acceptable_pair v 0 m (second K R h p q) fy ey
    1 (by decide) (wide_offer v hn K R h p q pr qr ph qh (le_of_lt pq) old)
  exact (not_lt_of_ge bound) (lt_min above (cq.trans_lt cmp))

theorem no_short_C_quote_if_strict (v : Price) (hn : ∀ g, 0≤v 0 g) {b : ℝ}
    (m : RowPotential v 0 b) (K R : Finset G) (h p q : G) (pr : p∉R) (qr : q∉R)
    (ph : p≠h) (qh : q≠h) (pq : v 0 q<v 0 p)
    (fx : Full (first K R h p q)) (ex : EFX v (first K R h p q))
    (above : b<val (v 0) K) (cq : b≤val (v 0) (insert q ({h} : Finset G)))
    (old : Accepts v 0 (second K R h p q) 2) : False := by
  have cmp : val (v 0) (insert q ({h} : Finset G))<val (v 0) (insert p ({h} : Finset G)) := by
    rw [val_insert _ _ _ (by simpa using qh), val_insert _ _ _ (by simpa using ph)]
    linarith
  have bound := row_potential_ge_acceptable_pair v 0 m (first K R h p q) fx ex
    1 (by decide) (short_offer v hn K R h p q pr qr ph qh (le_of_lt pq) old)
  exact (not_lt_of_ge bound) (lt_min above (cq.trans_lt cmp))

theorem qualified_B_offer (v : Price) (hn : ∀ g, 0≤v 0 g) (b : ℝ)
    (K R : Finset G) (h p q : G) (pr : p∉R) (qr : q∉R)
    (ph : p≠h) (qh : q≠h) (pq : v 0 q≤v 0 p)
    (old : (∃ j : Agent, j≠0 ∧ Accepts v 0 (first K R h p q) j ∧
        b≤val (v 0) (first K R h p q j)) ∨
      (∃ j : Agent, j≠0 ∧ Accepts v 0 (second K R h p q) j ∧
        b≤val (v 0) (second K R h p q j))) :
    (Accepts v 0 (first K R h p q) 1 ∧ b≤val (v 0) (first K R h p q 1)) ∨
    (Accepts v 0 (second K R h p q) 1 ∧ b≤val (v 0) (second K R h p q 1)) := by
  rcases old with ⟨j,jn,ac,pay⟩ | ⟨j,jn,ac,pay⟩ <;> fin_cases j
  · exact False.elim (jn rfl)
  · exact Or.inl ⟨ac,pay⟩
  · apply Or.inr
    refine ⟨wide_offer v hn K R h p q pr qr ph qh pq ac,pay.trans ?_⟩
    change val (v 0) (insert q R)≤val (v 0) (insert p R)
    rw [val_insert _ _ _ qr,val_insert _ _ _ pr]
    linarith
  · exact False.elim (jn rfl)
  · exact Or.inr ⟨ac,pay⟩
  · apply Or.inl
    refine ⟨short_offer v hn K R h p q pr qr ph qh pq ac,pay.trans ?_⟩
    change val (v 0) (insert q ({h}:Finset G))≤val (v 0) (insert p ({h}:Finset G))
    rw [val_insert _ _ _ (by simpa using qh), val_insert _ _ _ (by simpa using ph)]
    linarith

theorem no_bank_reply (v : Price) (X : Bills) (xf : Full X) (xe : EFX v X)
    (different : X 1≠X 0)
    (stationary : ∀ Z : Bills, Full Z → EFX v Z → Z 0=X 0)
    (offer : Accepts v 0 X 1) : ¬ Accepts v 1 X 0 := by
  intro reply
  let r : Equiv.Perm Agent := Equiv.swap 0 1
  have act : ∀ i, Accepts v i X (r i) := by
    intro i
    fin_cases i
    · exact offer
    · exact reply
    · exact xe 2
  have zf := full_reorder X xf r
  have ze := fair_reordered v X r act
  apply different
  simpa [reorder,r] using stationary (reorder X r) zf ze

theorem bank_reply_forces_first_quote (v : Price) (hn : ∀ g, 0≤v 0 g) (b : ℝ)
    (K R : Finset G) (h p q : G) (pr : p∉R) (qr : q∉R)
    (ph : p≠h) (qh : q≠h) (pq : v 0 q≤v 0 p)
    (yf : Full (second K R h p q)) (ye : EFX v (second K R h p q))
    (different : (insert p R : Finset G)≠K)
    (stationary : ∀ Z : Bills, Full Z → EFX v Z → Z 0=K)
    (reply : Accepts v 1 (second K R h p q) 0)
    (old : (∃ j : Agent, j≠0 ∧ Accepts v 0 (first K R h p q) j ∧
        b≤val (v 0) (first K R h p q j)) ∨
      (∃ j : Agent, j≠0 ∧ Accepts v 0 (second K R h p q) j ∧
        b≤val (v 0) (second K R h p q j))) :
    Accepts v 0 (first K R h p q) 1 ∧ b≤val (v 0) (first K R h p q 1) := by
  rcases qualified_B_offer v hn b K R h p q pr qr ph qh pq old with ha | hw
  · exact ha
  · exact False.elim (no_bank_reply v (second K R h p q) yf ye different stationary hw.1 reply)

theorem wide_bank_reply_crosses_first (v : Price) (hn : ∀ g, 0≤v 1 g)
    (K R : Finset G) (h p q : G) (pr : p∉R) (rn : R.Nonempty)
    (ph : p≠h) (qh : q≠h)
    (xf : Full (first K R h p q)) (xe : EFX v (first K R h p q))
    (different : (insert p ({h}:Finset G))≠K)
    (stationary : ∀ Z : Bills, Full Z → EFX v Z → Z 0=K)
    (offer : Accepts v 0 (first K R h p q) 1)
    (reply : Accepts v 1 (second K R h p q) 0) :
    Accepts v 1 (first K R h p q) 2 := by
  have prohibited := no_bank_reply v (first K R h p q) xf xe different stationary offer
  have short : ∀ x∈insert p ({h}:Finset G),
      val (v 1) ((insert p ({h}:Finset G)).erase x) ≤ val (v 1) K := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hh
    · have hq := reply 2 q (mem_insert_self _ _)
      change val (v 1) ((insert q ({h}:Finset G)).erase q)≤val (v 1) K at hq
      simpa [ph,qh] using hq
    · have xh : x=h := mem_singleton.mp hh
      subst x
      obtain ⟨r,rr⟩ := rn
      have rp : r≠p := fun e => pr (e ▸ rr)
      have found := reply 1 r (mem_insert_of_mem rr)
      change val (v 1) ((insert p R).erase r) ≤ val (v 1) K at found
      have ps : ({p} : Finset G)⊆(insert p R).erase r := by
        intro z zz
        rw [mem_singleton.mp zz]
        exact mem_erase.mpr ⟨rp.symm,mem_insert_self _ _⟩
      have le := (val_mono (v 1) hn ps).trans found
      rw [erase_insert_of_ne ph]
      simpa using le
  have fail : ¬ ∀ x∈insert q R, val (v 1) ((insert q R).erase x) ≤ val (v 1) K := by
    intro hw
    apply prohibited
    intro i x hx
    fin_cases i
    · exact val_erase_le (v 1) hn _ _ hx
    · exact short x hx
    · exact hw x hx
  push Not at fail
  obtain ⟨x,hx,ha⟩ := fail
  have gt := ha.trans_le (val_erase_le (v 1) hn x (insert q R) hx)
  intro i t ht
  fin_cases i
  · exact (val_erase_le (v 1) hn _ _ ht).trans (le_of_lt gt)
  · exact (short t ht).trans (le_of_lt gt)
  · exact val_erase_le (v 1) hn _ _ ht

theorem first_chain_rigid_C (v : Price) (K R : Finset G) (h p q : G)
    (hr : h∉R) (ph : p≠h) (qh : q≠h) (pq : p≠q)
    (xf : Full (first K R h p q)) (xe : EFX v (first K R h p q))
    (different : (insert p ({h}:Finset G))≠K)
    (cover : ∀ Z : Bills, Full Z → EFX v Z → Z=first K R h p q ∨ Z=second K R h p q)
    (a : Accepts v 0 (first K R h p q) 1)
    (b : Accepts v 1 (first K R h p q) 2) :
    ¬ Accepts v 2 (first K R h p q) 0 ∧ ¬ Accepts v 2 (first K R h p q) 1 := by
  let X := first K R h p q
  have moveA : ∀ Z : Bills, Full Z → EFX v Z → Z 0=K := by
    intro Z zf ze
    rcases cover Z zf ze with v1 | v2
    · rw [v1]; rfl
    · rw [v2]; rfl
  constructor
  · intro ac
    let r : Equiv.Perm Agent := Equiv.ofBijective ![1,2,0] (by decide)
    have act : ∀ i, Accepts v i X (r i) := by
      intro i; fin_cases i
      · exact a
      · exact b
      · exact ac
    have eq := moveA (reorder X r) (full_reorder X xf r) (fair_reordered v X r act)
    exact different eq
  · intro ac
    let r : Equiv.Perm Agent := Equiv.swap 1 2
    have act : ∀ i, Accepts v i X (r i) := by
      intro i; fin_cases i
      · exact xe 0
      · exact b
      · exact ac
    rcases cover (reorder X r) (full_reorder X xf r) (fair_reordered v X r act) with e | e
    · have eq := congrFun e (2:Agent)
      change insert p ({h}:Finset G)=insert q R at eq
      have hh : h∈insert p ({h}:Finset G) := mem_insert_of_mem (by simp)
      rw [eq] at hh
      exact (mem_insert.mp hh).elim (fun k => qh k.symm) hr
    · have eq := congrFun e (2:Agent)
      change insert p ({h}:Finset G)=insert q ({h}:Finset G) at eq
      have pm : p∈insert p ({h}:Finset G) := mem_insert_self _ _
      rw [eq] at pm
      exact (mem_insert.mp pm).elim pq (fun z => ph (mem_singleton.mp z))

theorem wide_bank_reply_forces_short_origins
    (v : Price) (n0 : ∀ g, 0≤v 0 g) (n1 : ∀ g, 0≤v 1 g) (ba bb bc : ℝ)
    (K R : Finset G) (h p q : G)
    (hr : h∉R) (pr : p∉R) (qr : q∉R) (rn : R.Nonempty)
    (ph : p≠h) (qh : q≠h) (pq : p≠q) (pref : v 0 q≤v 0 p)
    (xf : Full (first K R h p q)) (xe : EFX v (first K R h p q))
    (yf : Full (second K R h p q)) (ye : EFX v (second K R h p q))
    (xne : (insert p ({h}:Finset G))≠K) (yne : (insert p R : Finset G)≠K)
    (cover : ∀ Z : Bills, Full Z → EFX v Z → Z=first K R h p q ∨ Z=second K R h p q)
    (reply : Accepts v 1 (second K R h p q) 0)
    (aFloor : FloorAlternate v 0 (first K R h p q) ba ∨
      FloorAlternate v 0 (second K R h p q) ba)
    (bFloor : FloorAlternate v 1 (first K R h p q) bb ∨
      FloorAlternate v 1 (second K R h p q) bb)
    (cFloor : FloorAlternate v 2 (first K R h p q) bc ∨
      FloorAlternate v 2 (second K R h p q) bc)
    (noSame : ¬ (FloorAlternate v 1 (second K R h p q) bb ∧
      FloorAlternate v 2 (second K R h p q) bc)) :
    FloorAlternate v 1 (first K R h p q) bb ∧
    FloorAlternate v 2 (second K R h p q) bc := by
  have stationary : ∀ Z : Bills, Full Z → EFX v Z → Z 0=K := by
    intro Z zf ze
    rcases cover Z zf ze with eq | eq
    · rw [eq]; rfl
    · rw [eq]; rfl
  have ao := bank_reply_forces_first_quote v n0 ba K R h p q pr qr ph qh pref yf ye yne stationary reply (by
    rcases aFloor with ⟨j,jn,ac,_,hf⟩ | ⟨j,jn,ac,_,hf⟩
    · exact Or.inl ⟨j,jn,ac,hf⟩
    · exact Or.inr ⟨j,jn,ac,hf⟩)
  have bo := wide_bank_reply_crosses_first v n1 K R h p q pr rn ph qh xf xe xne stationary ao.1 reply
  have cr := first_chain_rigid_C v K R h p q hr ph qh pq xf xe xne cover ao.1 bo
  have cLast : FloorAlternate v 2 (second K R h p q) bc := by
    rcases cFloor with ⟨j,jn,ac,_,_⟩ | cy
    · fin_cases j
      · exact False.elim (cr.1 ac)
      · exact False.elim (cr.2 ac)
      · exact False.elim (jn rfl)
    · exact cy
  rcases bFloor with bx | byy
  · exact ⟨bx,cLast⟩
  · exact False.elim (noSame ⟨byy,cLast⟩)

end AllocationTheory.StationarySwitch
