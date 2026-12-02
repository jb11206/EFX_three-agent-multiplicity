import MinimumMultiplicity.ValuationTools.GuardedHouse
namespace ValuationTools.TwoCuts
open Finset
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
def pull (e : A ≃ B) (X : B → Fin 3) := fun a => X (e a)
private theorem recv (e : A ≃ B) (X : B → Fin 3) (j : Fin 3) :
    rece (pull e X) j = (rece X j).map e.symm.toEmbedding := by
  ext a
  constructor
  · intro h
    exact Finset.mem_map.mpr ⟨e a,(mem_rece _ _ _).mpr ((mem_rece (pull e X) j a).mp h),e.symm_apply_apply a⟩
  · intro h
    obtain ⟨b,hb,eq⟩ := Finset.mem_map.mp h
    change e.symm b = a at eq
    rw [←eq]
    simpa [pull] using (mem_rece _ _ _).mp hb
private theorem ver (e : A ≃ B) (S : Finset B) (a : A) :
    (S.map e.symm.toEmbedding).erase a = (S.erase (e a)).map e.symm.toEmbedding := by
  ext z
  simp only [Finset.mem_erase,Finset.mem_map_equiv]
  simpa using (show (z ≠ a ∧ e z ∈ S) ↔ (e z ≠ e a ∧ e z ∈ S) by simp)
private theorem pv (e : A ≃ B) (f : B → ℝ) (S : Finset B) :
    val (fun g => f (e g)) (S.map e.symm.toEmbedding) = val f S := by simp [val]
theorem transfer (e : A ≃ B) {v : Fin 3 → B → ℝ} {X : B → Fin 3} (ef : physicalEFX v X) :
    physicalEFX (fun i g => v i (e g)) (pull e X) := by
  intro i j ij g hg
  have hx : e g ∈ rece X j := (mem_rece _ _ _).mpr ((mem_rece (pull e X) j g).mp hg)
  rw [recv,recv,ver,pv,pv]
  exact ef i j ij (e g) hx

def singleOut (h : A) : A ≃ Option {g : A // g ≠ h} where
  toFun g := if e : g = h then none else some ⟨g,e⟩
  invFun
    | none => h
    | some a => a
  left_inv g := by by_cases e : g = h <;> simp [e]
  right_inv a := by cases a with
                    | none => simp
                    | some g => simp [g.property]

theorem physical_two (v : Fin 3 → A → ℝ) (nn : ∀ i g, 0 ≤ v i g)
    (h x y : A) (xh : x ≠ h) (yh : y ≠ h) (xy : x ≠ y)
    (guard : ∀ T : Finset A, h ∉ T → T.card ≤ Fintype.card {g : A // g ≠ h} - 2 →
      val (v 0) T ≤ v 0 h) :
    ∃ X Y : A → Fin 3, X ≠ Y ∧ rece X 0 = {h} ∧ rece Y 0 = {h} ∧
      physicalEFX v X ∧ physicalEFX v Y := by
  let e := singleOut h
  let w (i : Fin 3) (g : Option {g : A // g ≠ h}) := v i (e.symm g)
  have gn (i g) : 0 ≤ w i g := nn _ _
  let emb : {g : A // g ≠ h} ↪ A := ⟨Subtype.val,Subtype.val_injective⟩
  have gg (T : Finset {g : A // g ≠ h}) (cap : T.card ≤ Fintype.card {g : A // g ≠ h} - 2) :
      val (fun g => w 0 (some g)) T ≤ w 0 none := by
    have no : h ∉ T.map emb := by
      intro z
      obtain ⟨a,_,ha⟩ := Finset.mem_map.mp z
      exact a.property ha
    have ht := guard (T.map emb) no (by simpa using cap)
    simpa [val,emb,w,e,singleOut] using ht
  let xx : {g : A // g ≠ h} := ⟨x,xh⟩
  let yy : {g : A // g ≠ h} := ⟨y,yh⟩
  have dd : xx ≠ yy := fun eq => xy (congrArg Subtype.val eq)
  obtain ⟨X,Y,dt,ex,ey,fx,fy⟩ := two_with_guarded_house w gn gg dd
  have ne : pull e X ≠ pull e Y := by
    intro eq
    apply dt; funext g
    simpa [pull] using congrFun eq (e.symm g)
  have hou (Z : Option {g : A // g ≠ h} → Fin 3) (hz : rece Z 0 = {none}) :
      rece (pull e Z) 0 = {h} := by rw [recv,hz]; simp [e,singleOut]
  refine ⟨_,_,ne,hou _ ex,hou _ ey,?_,?_⟩
  · simpa [w] using transfer e fx
  · simpa [w] using transfer e fy

theorem physical_three_if_other (v : Fin 3 → A → ℝ) (nn : ∀ i g, 0 ≤ v i g)
    (h x y : A) (xh : x ≠ h) (yh : y ≠ h) (xy : x ≠ y)
    (guard : ∀ T : Finset A, h ∉ T → T.card ≤ Fintype.card {g : A // g ≠ h} - 2 →
      val (v 0) T ≤ v 0 h) {Z : A → Fin 3} (fz : physicalEFX v Z) (outside : rece Z 0 ≠ {h}) :
    ∃ X Y : A → Fin 3, X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧ physicalEFX v X ∧ physicalEFX v Y ∧ physicalEFX v Z := by
  obtain ⟨X,Y,ne,hx,hy,fx,fy⟩ := physical_two v nn h x y xh yh xy guard
  exact ⟨X,Y,ne,fun eq => outside (eq ▸ hx),fun eq => outside (eq ▸ hy),fx,fy,fz⟩
end ValuationTools.TwoCuts
