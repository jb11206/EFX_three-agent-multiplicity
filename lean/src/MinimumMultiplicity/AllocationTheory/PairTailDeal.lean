import MinimumMultiplicity.AllocationTheory.PairReleaseMarket
namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "Gg" => Fin (k+3)
local notation "Pay" => (Agent → Gg → ℝ)
local notation "Bundles" => (Agent → Finset Gg)

theorem physical_pair_tail_deal (v : Pay) (nn : ∀ i g,0≤v i g) (s a b : Gg) (ab : a≠b)
    (R : Finset Gg) (full : Full (![{s},{a,b},R]:Bundles)) (wide : 3≤R.card)
    (g t : Gg) (mg : g∈R) (mt : t∈R) (bg : ∀ x∈R,v 1 g≤v 1 x) (ct : ∀ x∈R,v 2 t≤v 2 x)
    (aS : Accepts v 0 ![{s},{a,b},R] 0) (aD : Accepts v 0 ![{s},{a,b},R] 1)
    (bs : v 1 s≤val (v 1) (R.erase g)) (bd : val (v 1) {a,b}≤val (v 1) (R.erase g))
    (cs : v 2 s≤val (v 2) (R.erase t)) (cd : val (v 2) {a,b}≤val (v 2) (R.erase t))
    (cPref : val (v 2) {a,b}≤v 2 s) (cap : val (v 2) R≤v 2 s+2*v 2 t) : OutsideBoth v {s} {a,b} := by
  classical
  let X : Bundles := ![{s},{a,b},R]
  let D : Finset Gg := {a,b}
  have dis (q : Gg) (hq : q∈D) : g≠q :=
    different_goods_of_different_rows X full (by decide : (2:Agent)≠1) mg hq
  have more (q : Gg) (hq : q∈D) : ∃ l,l≠q ∧ D={l,q} := by
    rcases Finset.mem_insert.mp hq with e|m
    · subst q;exact ⟨b,ab.symm,by unfold D;rw [Finset.pair_comm]⟩
    · have e := Finset.mem_singleton.mp m;subst q;exact ⟨a,ab,rfl⟩
  have cHead : Heads (v 2) (R.erase g) (v 2 s) := fun x mx => two_deletions_floor _ ct cap mg mx
  have cheapG := small_tail_atom (v 1) (nn 1) (by omega : 2≤R.card) mg bg
  have cheapT := small_tail_atom (v 2) (nn 2) (by omega : 2≤R.card) mt ct
  have cRe (q : Gg) (qm : q∈D) (compl : v 2 s<v 2 q+v 2 g) : OutsideBoth v {s} D := by
    obtain ⟨l,ne,names⟩ := more q qm
    have pp : Full (![{s},{l,q},R]:Bundles) := names ▸ full
    have acc : Accepts v 0 ![{s},{l,q},R] 0 := names ▸ aS
    have gd := dis q qm
    have bill : v 2 s≤val (v 2) {g,q} := by simpa [val,gd,add_comm] using compl.le
    have lo : v 2 l≤v 2 s := (singleton_floor _ (nn 2) (show l∈D by rw [names];simp)).trans cPref
    rw [names]
    exact repair_outside v nn s l q g ne R pp mg acc
      (covers_atom_in_large_tail v nn s l q g R (by omega) mg acc)
      (atom_bills _ (nn 1) s l q g _ bs (names ▸ bd) cheapG)
      ⟨bill,lo.trans bill,cHead.mono bill⟩
  have bRe (q : Gg) (qm : q∈D) (compl : val (v 1) (R.erase g)<v 1 q+v 1 g) : OutsideBoth v {s} D := by
    obtain ⟨l,ne,names⟩ := more q qm
    have pp : Full (![{s},{l,q},R]:Bundles) := names ▸ full
    have acc : Accepts v 0 ![{s},{l,q},R] 0 := names ▸ aS
    have td : t≠q := different_goods_of_different_rows X full (by decide : (2:Agent)≠1) mt qm
    have bill : val (v 1) (R.erase g)≤val (v 1) {t,q} := by
      have cost : val (v 1) {t,q}=v 1 t+v 1 q := by simp [val,td]
      rw [cost];linarith [bg t mt]
    have tail : val (v 1) (R.erase t)≤val (v 1) (R.erase g) := by
      linarith [bg t mt,val_erase (v 1) t R mt,val_erase (v 1) g R mg]
    have lo : v 1 l≤val (v 1) (R.erase g) := (singleton_floor _ (nn 1) (show l∈D by rw [names];simp)).trans bd
    have hd : Heads (v 1) (R.erase t) (val (v 1) {t,q}) := fun z mz =>
      (val_erase_le _ (nn 1) _ _ mz).trans (tail.trans bill)
    rw [names];apply outside_flip
    exact repair_outside (rowPrice flip12 v) (fun i j => nn (flip12 i) j) s l q t ne R pp mt acc
      (covers_atom_in_large_tail v nn s l q t R (by omega) mt acc)
      (atom_bills _ (nn 2) s l q t _ cs (names ▸ cd) cheapT)
      ⟨bs.trans bill,lo.trans bill,hd⟩
  by_cases cb : ∀ q∈D, v 2 q+v 2 g≤v 2 s
  · by_cases bz : ∀ q∈D,v 1 q+v 1 g≤val (v 1) (R.erase g)
    · have am : a∈D := Finset.mem_insert_self _ _
      have bm : b∈D := by simp [D]
      have aHead : Heads (v 0) (R.erase g) (val (v 0) {a,b}) := fun z mz =>
        (head_mono _ (nn 0) (Finset.erase_subset g R) z).trans (aD 2 z (Finset.mem_of_mem_erase mz))
      have e := main_efx v nn s a b g R ab (dis _ am) (dis _ bm) aHead bd
        (bz _ am) (bz _ bm) cPref (cb _ am) (cb _ bm) cHead
      have f := main_recut_full s a b g R full mg
      have avoid (j : Agent) (j2 : j≠2) : insert g D≠X j := by
        intro eq;have wrong : g∈X j := eq ▸ Finset.mem_insert_self g D
        exact j2 (full_owner_unique X full wrong mg)
      exact ⟨_,f,e,avoid 0 (by decide),avoid 1 (by decide)⟩
    · push Not at bz;obtain ⟨q,m,c⟩ := bz;exact bRe q m c
  · push Not at cb;obtain ⟨q,m,c⟩ := cb;exact cRe q m c
end AllocationTheory.AllInventory
