import MinimumMultiplicity.ValuationTools.TwoSingletons
namespace ValuationTools.TwoHouse
open ValuationTools.TwoCuts
variable {G : Type} [Fintype G] [DecidableEq G]
def remap (r : Equiv.Perm I) (X : G → I) := fun g => r (X g)
@[simp] theorem mapped_rece (r : Equiv.Perm I) (X : G → I) (i : I) :
    rece (remap r X) (r i) = rece X i := by ext g; simp [remap]
theorem row_transfer (r : Equiv.Perm I) (a : I → G → ℝ) {X : G → I}
    (good : physicalEFX (fun i => a (r i)) X) : physicalEFX a (remap r X) := by
  intro i j ij
  obtain ⟨i,rfl⟩ := r.surjective i
  obtain ⟨j,rfl⟩ := r.surjective j
  rw [mapped_rece,mapped_rece]
  exact good i j (fun e => ij (congrArg r e))
theorem remap_ne (r : Equiv.Perm I) {X Y : G → I} (ne : X ≠ Y) : remap r X ≠ remap r Y := by
  intro eq;apply ne;funext g;exact r.injective (congrFun eq g)
private theorem covered3 : ∀ a b c t : I, a ≠ b → a ≠ c → b ≠ c → t = a ∨ t = b ∨ t = c := by decide
private theorem rowCases : ∀ t : I, t = 0 ∨ t = 1 ∨ t = 2 := by decide
private theorem triple_perm {a b c : I} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ r : Equiv.Perm I, r 0 = a ∧ r 1 = b ∧ r 2 = c := by
  let f : I → Row := ![a,b,c]
  have inj : Function.Injective f := by
    intro i j e
    rcases rowCases i with rfl|rfl|rfl <;> rcases rowCases j with rfl|rfl|rfl <;> simp_all [f]
  have sur : Function.Surjective f := by
    intro i
    rcases covered3 a b c i ab ac bc with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  let r := Equiv.ofBijective f ⟨inj,sur⟩
  exact ⟨r,rfl,rfl,rfl⟩

theorem three_of_any_two_houses (a : I → G → ℝ) (nn : ∀ i g, 0 ≤ a i g) (X : G → I)
    (old : physicalEFX a X) {k i j : I} (ki : k ≠ i) (kj : k ≠ j) (ij : i ≠ j)
    (b c : G) (one : rece X i = {b}) (two : rece X j = {c}) (wide : 2 ≤ (rece X k).card) :
    PhysicalThree a := by
  obtain ⟨r,r0,r1,r2⟩ := triple_perm ki kj ij
  let a' := fun l => a (r l)
  let Z := remap r.symm X
  have o : physicalEFX a' Z := by
    apply row_transfer r.symm
    simpa [a'] using old
  have eqr (l : I) : rece Z l = rece X (r l) := by
    simpa [Z] using mapped_rece r.symm X (r l)
  obtain ⟨P,Q,S,pq,ps,qs,ep,eq,es⟩ :=
    two_houses_three a' (fun l g => nn _ _) Z o b c
      ((eqr 1).trans (r1 ▸ one)) ((eqr 2).trans (r2 ▸ two)) (by simpa only [eqr,r0] using wide)
  exact ⟨_,_,_,remap_ne r pq,remap_ne r ps,remap_ne r qs,
    row_transfer r _ ep,row_transfer r _ eq,row_transfer r _ es⟩
end ValuationTools.TwoHouse
