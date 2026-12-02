import MinimumMultiplicity.AllocationTheory.PairTailDeal
import MinimumMultiplicity.AllocationTheory.SingletonTerminal
namespace AllocationTheory.AllInventory
open ValuationTools.FiniteRepricing Finset
variable {k : Nat}
local notation "Gg" => Fin (k+3)
local notation "Pay" => (Agent → Gg → ℝ)
local notation "Bundles" => (Agent → Finset Gg)

theorem three_in_single_pair_terminal (v : Pay) (hp : Positive v) (X : Bundles) (hX : Admissible v X)
    (xy : val (v 0) (X 0)<val (v 0) (X 1))
    (max : ∀ W, Admissible v W → potential v W≤potential v X)
    (fail : ¬MatchingPattern (fun i j => Accepts v i X j)) (wide : 3≤(X 2).card)
    (s a b : Gg) (ab : a≠b)
    (shape : (X 0={s} ∧ X 1={a,b}) ∨ (X 1={s} ∧ X 0={a,b})) : 3 ≤ count v := by
  classical
  by_cases chooser : val (v 2) {s}≤val (v 2) {a,b}
  · apply three_if_disfavoured_house v hp X hX xy max fail wide
    refine ⟨s,?_⟩
    rcases shape with ⟨one,two⟩|⟨one,two⟩
    · exact Or.inl ⟨one,by simpa only [one,two] using chooser⟩
    · exact Or.inr ⟨one,by simpa only [one,two] using chooser⟩
  obtain ⟨g,t,dg,dt⟩ := terminal_data v hp X hX xy max fail
  have two := two_in_terminal_middle v hp X hX xy max dg dt
  have no0 : t∉X 0 := fun m => (by decide : (0:Agent)≠2) (full_owner_unique X hX.1 m dt.mem)
  have base : val (v 2) (X 2)≤val (v 2) (X 0)+2*v 2 t := by
    have high := dt.move;rw [val_insert _ _ _ no0] at high
    linarith [val_erase (v 2) t (X 2) dt.mem]
  have pref : val (v 2) {a,b}≤v 2 s := by simpa [val] using (le_of_not_ge chooser)
  have run (p : Equiv.Perm Agent) (p2 : p 2=2) (one : X (p 0)={s}) (pair : X (p 1)={a,b})
      (aS : Accepts v 0 X (p 0)) (aD : Accepts v 0 X (p 1))
      (bs : val (v 1) (X (p 0))≤val (v 1) ((X 2).erase g))
      (bd : val (v 1) (X (p 1))≤val (v 1) ((X 2).erase g))
      (cs : val (v 2) (X (p 0))≤val (v 2) ((X 2).erase t))
      (cd : val (v 2) (X (p 1))≤val (v 2) ((X 2).erase t))
      (cap : val (v 2) (X 0)≤v 2 s) : OutsideBoth v {s} {a,b} := by
    have chart : reorder X p = ![{s},{a,b},X 2] := by
      funext i;fin_cases i;exact one;exact pair;exact congrArg X p2
    have cost : val (v 2) (X 2)≤v 2 s+2*v 2 t := by linarith
    rw [one] at bs cs
    rw [pair] at bd cd
    apply physical_pair_tail_deal v (fun i q => (hp i q).le) s a b ab (X 2) (chart ▸ full_reorder X hX.1 p)
      wide g t dg.mem dt.mem dg.least dt.least (chart ▸ (accepts_reorder v 0 X p 0).mpr aS)
      (chart ▸ (accepts_reorder v 0 X p 1).mpr aD) _ bd _ cd pref cost
    · simpa [val] using bs
    · simpa [val] using cs
  rcases shape with ⟨one,pair⟩|⟨one,pair⟩
  · obtain ⟨Z,fz,ez,_,no⟩ := run (Equiv.refl Agent) rfl one pair hX.2.1 hX.2.2.1
      dg.overP.le dg.overQ.le dt.overP.le dt.overQ.le (by simp [one,val])
    exact three_of_outside_middle v _ two Z fz ez (pair ▸ no)
  · let p : Equiv.Perm Agent := Equiv.ofBijective ![1,0,2] (by decide)
    obtain ⟨Z,fz,ez,no,_⟩ := run p rfl one pair hX.2.2.1 hX.2.1 dg.overQ.le dg.overP.le dt.overQ.le dt.overP.le
      (by simpa only [pair] using pref)
    exact three_of_outside_middle v _ two Z fz ez (one ▸ no)

end AllocationTheory.AllInventory
