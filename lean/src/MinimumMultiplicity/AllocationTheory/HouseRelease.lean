import MinimumMultiplicity.AllocationTheory.FixedReceiptLaw
namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "Goods" => Fin (k+3)
local notation "Pay" => (Agent → Goods → ℝ)
local notation "Bundles" => (Agent → Finset Goods)
theorem singleton_floor (w : Goods → ℝ) (nn : ∀ g, 0≤w g) {g : Goods} {R : Finset Goods} (mem : g∈R) :
    w g ≤ val w R := by
  simpa [val] using val_mono w nn (Finset.singleton_subset_iff.mpr mem)

theorem two_deletions_floor (w : Goods → ℝ) {R : Finset Goods} {t : Goods} {cap : ℝ}
    (least : ∀ x∈R, w t≤w x) (paid : val w R≤cap+2*w t)
    {x y : Goods} (mx : x∈R) (my : y∈R.erase x) :
    val w ((R.erase x).erase y) ≤ cap := by
  have ex := val_erase w x R mx
  have ey := val_erase w y (R.erase x) my
  linarith [least x mx,least y (Finset.mem_of_mem_erase my)]

theorem physical_house_release (v : Pay) (nn : ∀ i g, 0≤v i g)
    (a : Goods) (E R : Finset Goods) (full : Full (![{a},E,R] : Bundles))
    (wide : 3≤R.card) (g t : Goods) (mg : g∈R)
    (bg : ∀ x∈R, v 1 g≤v 1 x) (ct : ∀ x∈R, v 2 t≤v 2 x)
    (aD : Accepts v 0 ![{a},E,R] 0)
    (bD : v 1 a ≤ val (v 1) (R.erase g)) (bE : val (v 1) E ≤ val (v 1) (R.erase g))
    (cD : v 2 a ≤ val (v 2) E) (cR : val (v 2) R≤val (v 2) E+2*v 2 t) :
    ∃ Y : Bundles, Full Y ∧ EFX v Y ∧ Y 0=insert g {a} ∧ Y 1=R.erase g ∧ Y 2=E := by
  classical
  let X : Bundles := ![{a},E,R]
  let Y : Bundles := ![insert g {a},R.erase g,E]
  have mf : Full (movePacket X 0 2 g) := movePacket_partition _ X full 0 2 (by decide) g mg
  have ye : reorder (movePacket X 0 2 g) flip12=Y := by funext i;fin_cases i <;> rfl
  have yf : Full Y := ye ▸ full_reorder _ mf flip12
  have ga : g≠a := by
    intro eq
    exact (by decide : (0:Agent)≠2) (full_owner_unique X full (g:=g) (i:=0) (j:=2) (by simpa [X,eq]) mg)
  have wa (i : Agent) : v i a ≤ val (v i) (Y 0) :=
    singleton_floor _ (nn i) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have pair (i : Agent) (x : Goods) (hx : x∈Y 0) {b : ℝ}
      (one : v i a≤b) (two : v i g≤b) : val (v i) ((Y 0).erase x)≤b := by
    change x∈insert g ({a}:Finset Goods) at hx
    rcases Finset.mem_insert.mp hx with e|m
    · subst x;simpa [Y,val,ga] using one
    · have e := Finset.mem_singleton.mp m;subst x;simpa [Y,val,ga,Ne.symm ga] using two
  have many : 1 < (R.erase g).card := by rw [Finset.card_erase_of_mem mg];omega
  obtain ⟨x,mx,y,my,xy⟩ := Finset.one_lt_card.mp many
  have bgpaid := (bg x (Finset.mem_of_mem_erase mx)).trans (singleton_floor _ (nn 1) mx)
  have by' : y∈R.erase x := Finset.mem_erase.mpr ⟨xy.symm,Finset.mem_of_mem_erase my⟩
  have gxy : g∈(R.erase x).erase y := by
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp my).1.symm,Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp mx).1.symm,mg⟩⟩
  have cgpaid := (singleton_floor _ (nn 2) gxy).trans (two_deletions_floor (v 2) ct cR (Finset.mem_of_mem_erase mx) by')
  refine ⟨Y,yf,?_,rfl,rfl,rfl⟩
  intro i j z mz
  fin_cases i <;> fin_cases j
  · exact val_erase_le _ (nn 0) _ _ mz
  · have h := aD 2 z (Finset.mem_of_mem_erase mz)
    have cut := head_mono (v 0) (nn 0) (Finset.erase_subset g R) z
    have bill : val (v 0) (R.erase z) ≤ v 0 a := by simpa [val] using h
    exact cut.trans (bill.trans (wa 0))
  · have bill : val (v 0) (E.erase z) ≤ v 0 a := by simpa [val] using aD 1 z mz
    exact bill.trans (wa 0)
  · exact pair 1 z mz bD bgpaid
  · exact val_erase_le _ (nn 1) _ _ mz
  · exact (val_erase_le _ (nn 1) _ _ mz).trans bE
  · exact pair 2 z mz cD cgpaid
  · exact two_deletions_floor (v 2) ct cR mg mz
  · exact val_erase_le _ (nn 2) _ _ mz

end AllocationTheory.AllInventory
