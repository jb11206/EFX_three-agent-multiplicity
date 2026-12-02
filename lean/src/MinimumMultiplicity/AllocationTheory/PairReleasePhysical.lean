import MinimumMultiplicity.AllocationTheory.HouseRelease
namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "Gg" => Fin (k+3)
local notation "Pay" => (Agent → Gg → ℝ)
local notation "Bundles" => (Agent → Finset Gg)
def Heads (w : Gg → ℝ) (S : Finset Gg) (b : ℝ) := ∀ z∈S, val w (S.erase z)≤b
theorem Heads.mono {w : Gg → ℝ} {S : Finset Gg} {a b : ℝ} (H : Heads w S a) (h : a≤b) :
    Heads w S b := fun z m => (H z m).trans h

theorem two_heaps (w : Gg → ℝ) (a b : Gg) (ab : a≠b) {c : ℝ} (ha : w a≤c) (hb : w b≤c) :
    Heads w {a,b} c := by
  intro z mem;rcases Finset.mem_insert.mp mem with eq|m
  · subst z;simpa [val,ab] using hb
  · obtain rfl := Finset.mem_singleton.mp m;simpa [val,ab,Ne.symm ab] using ha

theorem three_heaps (w : Gg → ℝ) (a b g : Gg) (ab : a≠b) (ga : g≠a) (gb : g≠b) {c : ℝ}
    (dab : val w {a,b}≤c) (dag : w a+w g≤c) (dbg : w b+w g≤c) : Heads w (insert g {a,b}) c := by
  intro z mem
  have cost := val_erase w z (insert g {a,b}) mem
  have bill : val w (insert g {a,b}) = w g+w a+w b := by simp [val,ga,gb,ab,add_assoc]
  rw [bill] at cost
  have d : w a+w b ≤ c := by simpa [val,ab] using dab
  rcases Finset.mem_insert.mp mem with eq|m
  · subst z;linarith
  · rcases Finset.mem_insert.mp m with eq|s
    · subst z;linarith
    · have eq := Finset.mem_singleton.mp s;subst z;linarith

theorem different_goods_of_different_rows (X : Bundles) (fx : Full X) {i j : Agent} (d : i≠j)
    {g h : Gg} (mg : g∈X i) (mh : h∈X j) : g≠h := by
  intro eq;exact d (full_owner_unique X fx mg (eq ▸ mh))

theorem main_recut_full (s a b g : Gg) (R : Finset Gg) (h : Full (![{s},{a,b},R]:Bundles))
    (mg : g∈R) : Full (![insert g {a,b},R.erase g,{s}] : Bundles) := by
  let X : Bundles := ![{s},{a,b},R]
  let p : Equiv.Perm Agent := Equiv.ofBijective ![1,2,0] (by decide)
  let W := reorder X p
  have fw := full_reorder X h p
  have mv : Full (movePacket W 0 1 g) := movePacket_partition _ W fw 0 1 (by decide) g mg
  have eq : movePacket W 0 1 g = ![insert g {a,b},R.erase g,{s}] := by funext i;fin_cases i <;> rfl
  exact eq ▸ mv

theorem repair_recut_full (s l q g : Gg) (lq : l≠q) (R : Finset Gg)
    (h : Full (![{s},{l,q},R]:Bundles)) (mg : g∈R) : Full (![{l,s},R.erase g,{g,q}]:Bundles) := by
  let X : Bundles := ![{s},{l,q},R]
  let W := reorder X flip12
  have fw := full_reorder X h flip12
  let V := movePacket W 0 2 l
  have fv : Full V := movePacket_partition _ W fw 0 2 (by decide) l (Finset.mem_insert_self _ _)
  have fm : Full (movePacket V 2 1 g) := movePacket_partition _ V fv 2 1 (by decide) g mg
  have eq : movePacket V 2 1 g = ![{l,s},R.erase g,{g,q}] := by
    funext i;fin_cases i
    · rfl
    · rfl
    · change insert g (({l,q}:Finset Gg).erase l)={g,q}
      simp [lq]
  exact eq ▸ fm

theorem repair_efx (v : Pay) (nn : ∀ i g, 0≤v i g) (s l q g : Gg)
    (ls : l≠s) (gq : g≠q) (R : Finset Gg)
    (a1 : Heads (v 0) (R.erase g) (v 0 s)) (a2 : v 0 q≤v 0 s) (ag : v 0 g≤v 0 s)
    (bills : ∀ t ∈ ({s,l,q,g}:Finset Gg),v 1 t≤val (v 1) (R.erase g))
    (c1 : v 2 s≤val (v 2) {g,q}) (c2 : v 2 l≤val (v 2) {g,q})
    (c3 : Heads (v 2) (R.erase g) (val (v 2) {g,q})) :
    EFX v (![{l,s},R.erase g,{g,q}]:Bundles) := by
  have add : v 0 s≤val (v 0) {l,s} := singleton_floor _ (nn 0) (by simp)
  intro i j z m;fin_cases i <;> fin_cases j
  · exact val_erase_le _ (nn 0) _ _ m
  · exact (a1 z m).trans add
  · exact (two_heaps _ _ _ gq ag a2 z m).trans add
  · exact two_heaps _ _ _ ls (bills l (by simp)) (bills s (by simp)) z m
  · exact val_erase_le _ (nn 1) _ _ m
  · exact two_heaps _ _ _ gq (bills g (by simp)) (bills q (by simp)) z m
  · exact two_heaps _ _ _ ls c2 c1 z m
  · exact c3 z m
  · exact val_erase_le _ (nn 2) _ _ m

theorem main_efx (v : Pay) (nn : ∀ i g, 0≤v i g) (s a b g : Gg) (R : Finset Gg)
    (ab : a≠b) (ga : g≠a) (gb : g≠b)
    (aR : Heads (v 0) (R.erase g) (val (v 0) {a,b}))
    (bQ : val (v 1) {a,b}≤val (v 1) (R.erase g))
    (bA : v 1 a+v 1 g≤val (v 1) (R.erase g)) (bB : v 1 b+v 1 g≤val (v 1) (R.erase g))
    (cQ : val (v 2) {a,b}≤v 2 s) (cA : v 2 a+v 2 g≤v 2 s) (cB : v 2 b+v 2 g≤v 2 s)
    (cR : Heads (v 2) (R.erase g) (v 2 s)) : EFX v (![insert g {a,b},R.erase g,{s}]:Bundles) := by
  have plus : val (v 0) {a,b}≤val (v 0) (insert g {a,b}) := val_mono _ (nn 0) (Finset.subset_insert ..)
  intro i j z m;fin_cases i <;> fin_cases j
  · exact val_erase_le _ (nn 0) _ _ m
  · exact (aR z m).trans plus
  · have eq : z=s := Finset.mem_singleton.mp m
    subst z;simpa [val] using val_nonneg _ (nn 0) (insert g {a,b})
  · exact three_heaps _ a b g ab ga gb bQ bA bB z m
  · exact val_erase_le _ (nn 1) _ _ m
  · have eq : z=s := Finset.mem_singleton.mp m
    subst z;simpa [val] using val_nonneg _ (nn 1) (R.erase g)
  · have t := three_heaps _ a b g ab ga gb cQ cA cB z m
    simpa [val] using t
  · simpa [val] using cR z m
  · exact val_erase_le _ (nn 2) _ _ m
end AllocationTheory.AllInventory
