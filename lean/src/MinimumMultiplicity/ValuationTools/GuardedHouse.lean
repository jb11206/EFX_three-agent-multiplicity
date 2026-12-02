import MinimumMultiplicity.ValuationTools.TwoCuts
namespace ValuationTools.TwoCuts
open Finset
variable {G : Type} [Fintype G] [DecidableEq G]
abbrev OProfile (G : Type) := Fin 3 → Option G → ℝ
def omap (S : Finset G) : Option G → Fin 3
  | none => 0
  | some g => if g ∈ S then 1 else 2
def rece {A : Type} [Fintype A] (X : A → Fin 3) (j : Fin 3) : Finset A :=
  Finset.univ.filter (fun a => X a = j)
@[simp] theorem mem_rece {A : Type} [Fintype A] (X : A → Fin 3) (j : Fin 3) (a : A) : a ∈ rece X j ↔ X a = j := by
  exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ a,h⟩⟩
def physicalEFX {A : Type} [Fintype A] [DecidableEq A]
    (v : Fin 3 → A → ℝ) (X : A → Fin 3) := ∀ i j : Fin 3, i ≠ j → ∀ g ∈ rece X j,
       val (v i) ((rece X j).erase g) ≤ val (v i) (rece X i)

def lifted (S : Finset G) : Finset (Option G) := S.map ⟨some,Option.some_injective _⟩
@[simp] theorem mnone (S : Finset G) : none ∉ lifted S := by simp [lifted]
@[simp] theorem msome {g : G} {S : Finset G} : some g ∈ lifted S ↔ g ∈ S := by simp [lifted]
@[simp] theorem rzero (S : Finset G) : rece (omap S) 0 = {none} := by
  ext g; cases g with
  | none => simp [omap]
  | some g => by_cases e : g ∈ S <;> simp [omap,e]
@[simp] theorem rone (S : Finset G) : rece (omap S) 1 = lifted S := by
  ext g; cases g with
  | none => simp [omap]
  | some g => by_cases e : g ∈ S <;> simp [omap,e]
@[simp] theorem rtwo (S : Finset G) : rece (omap S) 2 = lifted Sᶜ := by
  ext g; cases g with
  | none => simp [omap]
  | some g => by_cases e : g ∈ S <;> simp [omap,e]
@[simp] theorem val_lift (w : Option G → ℝ) (S : Finset G) :
    val w (lifted S) = val (fun x => w (some x)) S := by simp [val,lifted]
@[simp] theorem erase_lift (S : Finset G) (g : G) :
    (lifted S).erase (some g) = lifted (S.erase g) := by ext x; cases x <;> simp
@[simp] theorem omap_inj {S T : Finset G} : omap S = omap T ↔ S = T := by
  refine ⟨fun h => ?_,congrArg omap⟩
  ext x
  have eq := congrFun h (some x)
  by_cases xs : x ∈ S <;> by_cases xt : x ∈ T <;> simp_all [omap]

theorem card_guard {S : Finset G} (ne : nontriv S) {g : G} (hg : g ∈ S) :
    (S.erase g).card ≤ Fintype.card G - 2 := by
  have hp := Finset.card_pos.mpr ne.2
  have hs := Finset.card_compl_add_card S
  rw [Finset.card_erase_of_mem hg]
  omega

theorem mount (v : OProfile G) (nn : ∀ i g, 0 ≤ v i g)
    (guard : ∀ S : Finset G, S.card ≤ Fintype.card G - 2 →
       val (fun g => v 0 (some g)) S ≤ v 0 none)
    {S : Finset G} (ne : nontriv S)
    (ev : efx (fun g => v 1 (some g)) (fun g => v 2 (some g)) S) :
    physicalEFX v (omap S) := by
  have flip : nontriv Sᶜ := ⟨ne.2,by simpa using ne.1⟩
  have house (T : Finset G) (nt : nontriv T) :
       ∀ g ∈ lifted T, val (v 0) ((lifted T).erase g) ≤ val (v 0) {none} := by
    intro g hg; cases g with
    | none => simp at hg
    | some g =>
      have paid := guard (T.erase g) (card_guard nt (msome.mp hg))
      simpa only [erase_lift,val_lift,show val (v 0) {none} = v 0 none by simp [val]] using paid
  have singleton (w : Option G → ℝ) (pos : ∀ g, 0 ≤ w g) (T : Finset (Option G)) :
      ∀ g ∈ ({none} : Finset (Option G)), val w (({none} : Finset (Option G)).erase g) ≤ val w T := by
    intro g hg; have e : g = none := by simpa using hg
    subst g; simpa [val] using val_nonneg pos T
  have left : ∀ g ∈ lifted Sᶜ, val (v 1) ((lifted Sᶜ).erase g) ≤ val (v 1) (lifted S) := by
    intro g hg; cases g with
    | none => simp at hg
    | some g => simpa using ev.1 g (msome.mp hg)
  have right : ∀ g ∈ lifted S, val (v 2) ((lifted S).erase g) ≤ val (v 2) (lifted Sᶜ) := by
    intro g hg; cases g with
    | none => simp at hg
    | some g =>
      have he := ev.2 g (by simpa using msome.mp hg)
      simpa using he
  intro i j ij
  have cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> decide
  rcases cases i with rfl|rfl|rfl <;> rcases cases j with rfl|rfl|rfl <;> simp only [rone,rtwo,rzero] <;>
    first | exact (ij rfl).elim | exact house S ne | exact house Sᶜ flip |
          exact singleton _ (nn _) _ | exact left | exact right

theorem two_with_guarded_house (v : OProfile G) (nn : ∀ i g, 0 ≤ v i g)
    (guard : ∀ S : Finset G, S.card ≤ Fintype.card G - 2 →
       val (fun g => v 0 (some g)) S ≤ v 0 none) {x y : G} (xy : x ≠ y) :
    ∃ X Y : Option G → Fin 3, X ≠ Y ∧ rece X 0 = {none} ∧ rece Y 0 = {none} ∧
      physicalEFX v X ∧ physicalEFX v Y := by
  obtain ⟨S,T,st,ns,nt,es,et⟩ := two _ _ (fun g => nn 1 (some g)) (fun g => nn 2 (some g)) xy
  exact ⟨omap S,omap T,fun eq => st (omap_inj.mp eq),rzero _,rzero _,mount _ nn guard ns es,mount _ nn guard nt et⟩

end ValuationTools.TwoCuts
