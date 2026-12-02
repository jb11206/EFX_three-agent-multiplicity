import MinimumMultiplicity.AllocationTheory.HouseRelease
import MinimumMultiplicity.AllocationTheory.TerminalStock
namespace AllocationTheory.AllInventory
open ValuationTools.FiniteRepricing Finset
variable {k : Nat}
local notation "Gg" => Fin (k+3)
local notation "Pay" => (Agent → Gg → ℝ)
local notation "Bundles" => (Agent → Finset Gg)

theorem three_of_outside_middle (v : Pay) (Q : Finset Gg) (two : TwoWith v Q)
    (Z : Bundles) (fz : Full Z) (ez : EFX v Z) (outside : Z 0≠Q) : 3 ≤ count v := by
  obtain ⟨X,Y,fx,ex,fy,ey,xq,yq,xy⟩ := two
  have inj' (U W : Bundles) (fu : Full U) (fw : Full W) (ne : U≠W) : physicalOwner U fu ≠ physicalOwner W fw := by
    intro h;apply ne;funext j;rw [←physical_packet U fu j,←physical_packet W fw j]
    exact congrArg (fun t => packet t j) h
  have xz : X≠Z := fun eq => outside (eq ▸ xq)
  have yz : Y≠Z := fun eq => outside (eq ▸ yq)
  exact three_count_of_three (inj' X Y fx fy xy) (inj' X Z fx fz xz) (inj' Y Z fy fz yz)
    (physical_fair v X fx ex) (physical_fair v Y fy ey) (physical_fair v Z fz ez)

theorem three_if_disfavoured_house (v : Pay) (hp : Positive v) (X : Bundles) (hX : Admissible v X)
    (xy : val (v 0) (X 0)<val (v 0) (X 1))
    (max : ∀ W, Admissible v W → potential v W≤potential v X)
    (fail : ¬MatchingPattern (fun i j => Accepts v i X j)) (wide : 3≤(X 2).card)
    (house : ∃ a, (X 0={a} ∧ val (v 2) (X 0)≤val (v 2) (X 1)) ∨
                   (X 1={a} ∧ val (v 2) (X 1)≤val (v 2) (X 0))) : 3 ≤ count v := by
  classical
  obtain ⟨g,t,dg,dt⟩ := terminal_data v hp X hX xy max fail
  have two := two_in_terminal_middle v hp X hX xy max dg dt
  have n0 : t∉X 0 := fun mt => (by decide : (0:Agent)≠2) (full_owner_unique X hX.1 mt dt.mem)
  have bound : val (v 2) (X 2)≤val (v 2) (X 0)+2*v 2 t := by
    have high := dt.move;rw [val_insert _ _ _ n0] at high
    linarith [val_erase (v 2) t (X 2) dt.mem]
  have maker (p : Equiv.Perm Agent) (a : Gg) (tail : p 2=2) (single : X (p 0)={a})
      (ap : Accepts v 0 X (p 0))
      (bd : val (v 1) (X (p 0))≤val (v 1) ((X 2).erase g))
      (be : val (v 1) (X (p 1))≤val (v 1) ((X 2).erase g))
      (cd : val (v 2) (X (p 0))≤val (v 2) (X (p 1)))
      (largest : val (v 2) (X 0)≤val (v 2) (X (p 1))) : 3 ≤ count v := by
    let E := X (p 1)
    have name : reorder X p=![{a},E,X 2] := by
      funext i;fin_cases i
      · exact single
      · rfl
      · exact congrArg X tail
    have ad : Accepts v 0 ![{a},E,X 2] 0 := name ▸ (accepts_reorder v 0 X p 0).mpr ap
    have bf : Full (![{a},E,X 2] : Bundles) := name ▸ full_reorder X hX.1 p
    have bd' : v 1 a≤val (v 1) ((X 2).erase g) := by simpa [single,val] using bd
    have cd' : v 2 a≤val (v 2) E := by simpa [single,val,E] using cd
    have cap : val (v 2) (X 2)≤val (v 2) E+2*v 2 t := by dsimp [E];linarith
    obtain ⟨Z,fz,ez,actual,_,_⟩ := physical_house_release v (fun i b => (hp i b).le) a E (X 2) bf
      wide g t dg.mem dg.least dt.least ad bd' be cd' cap
    apply three_of_outside_middle v (X 1) two Z fz ez
    intro eq
    have in1 : g∈X 1 := eq ▸ (actual ▸ Finset.mem_insert_self g ({a}:Finset Gg))
    exact (by decide : (1:Agent)≠2) (full_owner_unique X hX.1 in1 dg.mem)
  obtain ⟨a,lo|hi⟩ := house
  · exact maker (Equiv.refl Agent) a rfl lo.1 hX.2.1 dg.overP.le dg.overQ.le lo.2 lo.2
  · let p : Equiv.Perm Agent := Equiv.ofBijective ![1,0,2] (by decide)
    exact maker p a rfl hi.1 hX.2.2.1 dg.overQ.le dg.overP.le hi.2 le_rfl

theorem three_in_two_house_terminal (v : Pay) (hp : Positive v) (X : Bundles) (hX : Admissible v X)
    (xy : val (v 0) (X 0)<val (v 0) (X 1))
    (max : ∀ W, Admissible v W → potential v W≤potential v X)
    (fail : ¬MatchingPattern (fun i j => Accepts v i X j)) (wide : 3≤(X 2).card)
    (p q : Gg) (singleP : X 0={p}) (singleQ : X 1={q}) : 3 ≤ count v := by
  apply three_if_disfavoured_house v hp X hX xy max fail wide
  rcases le_total (val (v 2) (X 0)) (val (v 2) (X 1)) with a|b
  · exact ⟨p,Or.inl ⟨singleP,a⟩⟩
  · exact ⟨q,Or.inr ⟨singleQ,b⟩⟩
end AllocationTheory.AllInventory
