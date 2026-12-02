import MinimumMultiplicity.ValuationTools.HouseMount
namespace ValuationTools.TwoHouse
open Finset ValuationTools.TwoCuts
variable {G : Type} [Fintype G] [DecidableEq G]
noncomputable def bucket (s : Fin 4 ↪ G) (g : G) : Fin 5 := by
  classical exact if h : ∃ k, s k = g then (Classical.choose h).castSucc else 4
@[simp] theorem bucket_on (s : Fin 4 ↪ G) (k : Fin 4) : bucket s (s k) = k.castSucc := by
  classical
  have h : ∃ j, s j = s k := ⟨k,rfl⟩
  have eq : Classical.choose h = k := s.injective (Classical.choose_spec h)
  simp only [bucket,dif_pos h,eq]
theorem bucket_eq (s : Fin 4 ↪ G) (g : G) (k : Fin 4) :
    bucket s g = k.castSucc ↔ g = s k := by
  classical
  by_cases h : ∃ j, s j = g
  · obtain ⟨j,rfl⟩ := h
    simp
  · have ne : (4 : Fin 5) ≠ k.castSucc := by fin_cases k <;> decide
    simp only [bucket,dif_neg h,ne,false_iff]
    exact fun e => h ⟨k,e.symm⟩
theorem fibre_single (s : Fin 4 ↪ G) (k : Fin 4) :
    fibre (bucket s) k.castSucc = {s k} := by ext g; simp [bucket_eq]
noncomputable def tailSet (s : Fin 4 ↪ G) := fibre (bucket s) 4

noncomputable def floorPrice (f : G → ℝ) (s : Fin 4 ↪ G) : ℝ := by
  classical
  exact if ne : (tailSet s).Nonempty then f (Classical.choose (Finset.exists_min_image (tailSet s) f ne)) else f (s 2) + f (s 3)
theorem floor_attained {f : G → ℝ} {s : Fin 4 ↪ G} (ne : (tailSet s).Nonempty) :
    ∃ g ∈ tailSet s, floorPrice f s = f g ∧ ∀ y ∈ tailSet s, f g ≤ f y := by
  classical
  let h := Finset.exists_min_image (tailSet s) f ne
  obtain ⟨mem,sm⟩ := Classical.choose_spec h
  exact ⟨_,mem,by simp only [floorPrice,dif_pos ne,h],sm⟩
theorem floor_le {f : G → ℝ} {s : Fin 4 ↪ G} {g : G} (hg : g ∈ tailSet s) :
    floorPrice f s ≤ f g := by
  obtain ⟨u,_,eq,lo⟩ := floor_attained (f:=f) ⟨g,hg⟩
  exact eq ▸ lo _ hg
noncomputable def market (a : I → G → ℝ) (s : Fin 4 ↪ G) : W :=
  ⟨fun i => a i (s 0), fun i => a i (s 1),fun i => a i (s 2),fun i => a i (s 3),
    fun i => val (a i) (tailSet s),fun i => floorPrice (a i) s⟩

theorem marker_mount (a : I → G → ℝ) (s : Fin 4 ↪ G) : Mounted a (bucket s) (market a s) := by
  classical
  constructor
  · intro i k
    have h (j : Fin 4) : val (a i) (fibre (bucket s) j.castSucc) = a i (s j) := by simp [fibre_single,TwoCuts.val]
    fin_cases k
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 3
    · rfl
  · intro i g
    by_cases h : ∃ k, s k = g
    · obtain ⟨k,rfl⟩ := h
      rw [bucket_on];fin_cases k <;> exact le_rfl
    · have eq : bucket s g = 4 := by simp [bucket,h]
      rw [eq]
      exact floor_le ((in_fibre _ _ _).mpr eq)
  · intro k; exact ⟨s k,bucket_on _ _⟩

def PhysicalThree (a : I → G → ℝ) : Prop := ∃ X Y Z : G → I,
  X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧ physicalEFX a X ∧ physicalEFX a Y ∧ physicalEFX a Z

theorem from_actual_seed (a : I → G → ℝ) (nn : ∀ i g, 0 ≤ a i g) (s : Fin 4 ↪ G)
    (uv : a 0 (s 2) ≤ a 0 (s 3))
    (vt : ∀ g ∈ tailSet s, a 0 (s 3) ≤ a 0 g)
    (old : physicalEFX a (planMap (bucket s) p12000)) :
    Stock (market a s) ∧
     (0 ≤ (market a s).r 0 - (market a s).v 0 ∨ ∀ i, (market a s).r i = 0) := by
  classical
  let w := market a s
  have mt := marker_mount a s
  have dr (i : I) : 0 ≤ w.d i := by
    by_cases h : (tailSet s).Nonempty
    · obtain ⟨g,_,eq,_⟩ := floor_attained (f:=a i) h
      change 0 ≤ floorPrice (a i) s
      rw [eq];exact nn i g
    · simpa [w,market,floorPrice,h] using add_nonneg (nn i (s 2)) (nn i (s 3))
  have vb : w.v 0 ≤ w.d 0 := by
    by_cases h : (tailSet s).Nonempty
    · obtain ⟨g,mem,eq,_⟩ := floor_attained (f:=a 0) h
      change a 0 (s 3) ≤ floorPrice (a 0) s
      rw [eq];exact vt g mem
    · simp [w,market,floorPrice,h,nn]
  have cap (i : I) (ni : i ≠ 0) (g : G) (mg : p12000 (bucket s g) = 0) :
      pays w i p12000 0 - a i g ≤ pays w i p12000 i := by
    have hg : g ∈ rece (planMap (bucket s) p12000) 0 := (mem_rece _ _ _).mpr mg
    have hh := old i 0 ni g hg
    have vv := val_erase (w:=a i) hg
    rw [mt.total] at vv hh
    linarith
  have big (i : I) (ni : i ≠ 0) :
      pays w i p12000 0 - w.d i ≤ pays w i p12000 i := by
    by_cases h : (tailSet s).Nonempty
    · obtain ⟨g,mem,eq,_⟩ := floor_attained (f:=a i) h
      have mg := (in_fibre _ _ _).mp mem
      change pays w i p12000 0 - floorPrice (a i) s ≤ _
      rw [eq]
      exact cap i ni g (by rw [mg];rfl)
    · have empty := Finset.not_nonempty_iff_eq_empty.mp h
      have aff := val_nonneg (nn i) (rece (planMap (bucket s) p12000) i)
      rw [mt.total] at aff
      have z : pays w i p12000 0 - w.d i = 0 := by simp [pays,p12000,w,market,floorPrice,h,empty,TwoCuts.val]
      exact z ▸ aff
  have r1 := cap 1 (by decide)
  have r2 := cap 2 (by decide)
  have b1 := big 1 (by decide)
  have b2 := big 2 (by decide)
  have a1 := r1 (s 2) (by rw [bucket_on];rfl)
  have b1' := r1 (s 3) (by rw [bucket_on];rfl)
  have a2 := r2 (s 2) (by rw [bucket_on];rfl)
  have b2' := r2 (s 3) (by rw [bucket_on];rfl)
  simp [pays,p12000] at a1 b1' a2 b2' b1 b2
  change _ ≤ w.b 1 + w.u 1 at a1
  change _ ≤ w.b 1 + w.v 1 at b1'
  change _ ≤ w.c 2 + w.u 2 at a2
  change _ ≤ w.c 2 + w.v 2 at b2'
  change w.u 0 ≤ w.v 0 at uv
  have pp : 0 ≤ w.u 0 + w.v 0 + w.r 0 := add_nonneg (add_nonneg (nn 0 _) (nn 0 _)) (val_nonneg (nn 0) _)
  change Stock w ∧ _
  constructor
  · constructor <;> first
     | exact nn _ _
     | exact val_nonneg (nn _) _
     | exact dr _
     | linarith [a1,b1',a2,b2',b1,b2,uv,vb,pp]
  · by_cases h : (tailSet s).Nonempty
    · obtain ⟨g,mem⟩ := h
      have tot : a 0 g ≤ val (a 0) (tailSet s) := by
        have ee := val_erase (w := a 0) mem
        linarith [val_nonneg (nn 0) ((tailSet s).erase g)]
      exact Or.inl (sub_nonneg.mpr ((vt g mem).trans tot))
    · have eq := Finset.not_nonempty_iff_eq_empty.mp h
      exact Or.inr (fun i => by simp [market,eq,TwoCuts.val])
end ValuationTools.TwoHouse
