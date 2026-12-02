import MinimumMultiplicity.AllocationTheory.PotentialRestriction

namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

theorem outsider_two_high_cap (v : Price) (hp : Positive v) {b : ℝ}
    (max : MaximalPotential v b) (U W V : Finset G)
    (full : Full (![U,W,V] : Bills)) (i : Agent) (hi : i ≠ 0)
    (paid : Accepts v i ![U,W,V] 2) :
    ¬ (b < val (v 0) U ∧ b < val (v 0) W) := by
  intro hh
  have stop (inc : ∃ T, Admissible v T ∧ b < potential v T) : False := by
    obtain ⟨T,ad,inc⟩ := inc
    obtain ⟨_,_,_,upper⟩ := max
    exact (not_lt_of_ge (upper T ad)) inc
  have ii : i=1 ∨ i=2 := by
    fin_cases i
    · exact False.elim (hi rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases lt_trichotomy (val (v 0) U) (val (v 0) W) with lt | eq | gt
  · have dwu : Disjoint W U :=
      full_disjoint ![U,W,V] full (i:=1) (j:=0) (by decide)
    have dwv : Disjoint W V :=
      full_disjoint ![U,W,V] full (i:=1) (j:=2) (by decide)
    have duv : Disjoint U V :=
      full_disjoint ![U,W,V] full (i:=0) (j:=2) (by decide)
    have fs : Full (![W,U,V] : Bills) := by
      refine full_three W U V dwu dwv duv ?_
      intro g
      obtain ⟨j,hj,_⟩ := full.2 g (by simp)
      fin_cases j
      · exact Or.inr (Or.inl hj)
      · exact Or.inl hj
      · exact Or.inr (Or.inr hj)
    have ps : Accepts v i ![W,U,V] 2 := by
      intro j g hg
      fin_cases j
      · exact paid 1 g hg
      · exact paid 0 g hg
      · exact paid 2 g hg
    exact stop (trim_expensive_piece v hp W U V fs i ii ps b hh.1 lt)
  · have nn : ∀ g, 0 ≤ v 0 g := fun g => (hp 0 g).le
    have hu : ∀ g ∈ U, val (v 0) (U.erase g) ≤ val (v 0) W := by
      intro g hg
      exact (val_erase_le (v 0) nn g U hg).trans_eq eq
    have hw : ∀ g ∈ W, val (v 0) (W.erase g) ≤ val (v 0) U := by
      intro g hg
      exact (val_erase_le (v 0) nn g W hg).trans_eq eq.symm
    have ps : Accepts v 1 ![U,W,V] 2 ∨ Accepts v 2 ![U,W,V] 2 := by
      rcases ii with rfl | rfl
      · exact Or.inl paid
      · exact Or.inr paid
    exact stop (repair_above v hp U W V full b hh.1 hh.2 hw hu ps)
  · exact stop (trim_expensive_piece v hp U W V full i ii paid b hh.2 gt)

theorem shadow_full (F P Q : Finset G)
    (old : Full (![F,P,Q] : Bills)) (f x y : G)
    (fF : f ∈ F) (xQ : x ∈ Q) (yQ : y ∈ Q) (xy : x ≠ y) :
    Full (![insert x (F.erase f), insert f ((Q.erase x).erase y), insert y P] : Bills) := by
  have fpd : Disjoint F P :=
    full_disjoint ![F,P,Q] old (i:=0) (j:=1) (by decide)
  have fqd : Disjoint F Q :=
    full_disjoint ![F,P,Q] old (i:=0) (j:=2) (by decide)
  have pqd : Disjoint P Q :=
    full_disjoint ![F,P,Q] old (i:=1) (j:=2) (by decide)
  let Z := (Q.erase x).erase y
  let U := insert x (F.erase f)
  let W := insert f Z
  let V := insert y P
  change Full (![U,W,V] : Bills)
  have fq : ∀ {g}, g ∈ F → g ∈ Q → False := by
    intro g a b
    exact disjoint_left.mp fqd a b
  have fp : ∀ {g}, g ∈ F → g ∈ P → False := by
    intro g a b
    exact disjoint_left.mp fpd a b
  have pq : ∀ {g}, g ∈ P → g ∈ Q → False := by
    intro g a b
    exact disjoint_left.mp pqd a b
  have xf : x ≠ f := fun h => fq (h.symm ▸ fF) xQ
  have fy : f ≠ y := fun h => fq fF (h.symm ▸ yQ)
  have hzQ {g : G} (h : g ∈ Z) : g ∈ Q :=
    (mem_erase.mp (mem_erase.mp h).2).2
  have xz : x ∉ Z := fun h =>
    (mem_erase.mp (mem_erase.mp h).2).1 rfl
  have yz : y ∉ Z := fun h => (mem_erase.mp h).1 rfl
  refine full_three U W V ?_ ?_ ?_ ?_
  · apply disjoint_left.mpr
    intro g hu hw
    rcases mem_insert.mp hu with rfl | he
    · rcases mem_insert.mp hw with hx | hz
      · exact xf hx
      · exact xz hz
    · rcases mem_insert.mp hw with hf | hz
      · exact (mem_erase.mp he).1 hf
      · exact fq (mem_erase.mp he).2 (hzQ hz)
  · apply disjoint_left.mpr
    intro g hu hv
    rcases mem_insert.mp hu with rfl | he
    · rcases mem_insert.mp hv with h | hp
      · exact xy h
      · exact pq hp xQ
    · rcases mem_insert.mp hv with rfl | hp
      · exact fq (mem_erase.mp he).2 yQ
      · exact fp (mem_erase.mp he).2 hp
  · apply disjoint_left.mpr
    intro g hw hv
    rcases mem_insert.mp hw with rfl | hz
    · rcases mem_insert.mp hv with h | hp
      · exact fy h
      · exact fp fF hp
    · rcases mem_insert.mp hv with rfl | hp
      · exact yz hz
      · exact pq hp (hzQ hz)
  · intro g
    obtain ⟨i,h,_⟩ := old.2 g (by simp)
    fin_cases i
    · have hF : g ∈ F := h
      by_cases e : g=f
      · exact Or.inr (Or.inl (mem_insert.mpr (Or.inl e)))
      · exact Or.inl (mem_insert.mpr (Or.inr (mem_erase.mpr ⟨e,hF⟩)))
    · have hP : g ∈ P := h
      exact Or.inr (Or.inr (mem_insert_of_mem hP))
    · have hQ : g ∈ Q := h
      by_cases ex : g=x
      · exact Or.inl (mem_insert.mpr (Or.inl ex))
      · by_cases ey : g=y
        · exact Or.inr (Or.inr (mem_insert.mpr (Or.inl ey)))
        · exact Or.inr (Or.inl (mem_insert_of_mem
            (mem_erase.mpr ⟨ey,mem_erase.mpr ⟨ex,hQ⟩⟩)))

theorem shadow_mixed_veto (v : Price) (hp : Positive v) {b : ℝ}
    (max : MaximalPotential v b) (F P Q : Finset G)
    (old : Full (![F,P,Q] : Bills)) (f x y : G)
    (fF : f ∈ F) (xQ : x ∈ Q) (yQ : y ∈ Q) (xy : x ≠ y)
    (a₁ : b < val (v 0) (F.erase f) + v 0 x)
    (a₂ : b < val (v 0) ((Q.erase x).erase y) + v 0 f)
    (c₁ : val (v 2) (F.erase f) + v 2 x ≤ val (v 2) P + v 2 y)
    (cz : val (v 2) ((Q.erase x).erase y) ≤ val (v 2) P + v 2 y) :
    ∃ z ∈ (Q.erase x).erase y,
      val (v 2) P + v 2 y < val (v 2) (((Q.erase x).erase y).erase z) + v 2 f := by
  let Z := (Q.erase x).erase y
  let U := insert x (F.erase f)
  let W := insert f Z
  let V := insert y P
  have fg : Disjoint F Q :=
    full_disjoint ![F,P,Q] old (i:=0) (j:=2) (by decide)
  have pg : Disjoint P Q :=
    full_disjoint ![F,P,Q] old (i:=1) (j:=2) (by decide)
  have xu : x ∉ F.erase f := fun hx =>
    disjoint_left.mp fg (mem_erase.mp hx).2 xQ
  have fw : f ∉ Z := fun hf =>
    disjoint_left.mp fg fF ((mem_erase.mp (mem_erase.mp hf).2).2)
  have yv : y ∉ P := fun hy => disjoint_left.mp pg hy yQ
  have au : b < val (v 0) U := by
    rw [show val (v 0) U = _ from val_insert (v 0) x _ xu]
    linarith
  have aw : b < val (v 0) W := by
    rw [show val (v 0) W = _ from val_insert (v 0) f _ fw]
    change b < val (v 0) Z + v 0 f at a₂
    linarith
  have cV : val (v 2) V = val (v 2) P + v 2 y := by
    rw [show val (v 2) V = _ from val_insert (v 2) y _ yv]
    exact add_comm _ _
  have cu : val (v 2) U ≤ val (v 2) V := by
    rw [show val (v 2) U = _ from val_insert (v 2) x _ xu,cV]
    linarith
  have full : Full (![U,W,V] : Bills) := shadow_full F P Q old f x y fF xQ yQ xy
  have no : ¬Accepts v 2 ![U,W,V] 2 := fun acc =>
    outsider_two_high_cap v hp max U W V full 2 (by decide) acc ⟨au,aw⟩
  unfold Accepts at no
  push Not at no
  obtain ⟨j,g,hg,veto⟩ := no
  have nn : ∀ a, 0 ≤ v 2 a := fun a => (hp 2 a).le
  fin_cases j
  · exact False.elim ((not_lt_of_ge ((val_erase_le (v 2) nn g U hg).trans cu)) veto)
  · change g ∈ W at hg
    change val (v 2) V < val (v 2) (W.erase g) at veto
    by_cases gf : g=f
    · subst g
      have ez : W.erase f = Z := by simp [W,fw]
      rw [ez,cV] at veto
      exact False.elim ((not_lt_of_ge cz) veto)
    · have gz : g ∈ Z := (mem_insert.mp hg).resolve_left gf
      have ez : W.erase g = insert f (Z.erase g) := by
        ext t; simp only [W,mem_erase,mem_insert]; aesop
      rw [ez,cV,val_insert (v 2) f _ (fun h => fw (mem_erase.mp h).2)] at veto
      exact ⟨g,gz,by linarith⟩
  · exact False.elim ((not_lt_of_ge (val_erase_le (v 2) nn g V hg)) veto)

theorem shadow_triple_impossible (v : Price) (hp : Positive v) {b : ℝ}
    (max : MaximalPotential v b) (F P Q : Finset G)
    (old : Full (![F,P,Q] : Bills)) (f p x y z : G)
    (fF : f ∈ F) (pP : p ∈ P) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (triple : Q = {x,y,z}) (floor : b = val (v 0) Q)
    (a₁ : b < val (v 0) (F.erase f) + v 0 x)
    (aFee : v 0 x + v 0 y < v 0 f)
    (c₁ : val (v 2) (F.erase f) + v 2 x ≤ v 2 y + v 2 z)
    (c₂ : v 2 y + v 2 z < val (v 2) (P.erase p) + v 2 x)
    (cmin : v 2 x ≤ v 2 y)
    (cf : v 2 f ≤ v 2 y + v 2 z) : False := by
  have xQ : x ∈ Q := by simp [triple]
  have yQ : y ∈ Q := by simp [triple]
  have hZ : (Q.erase x).erase y = {z} := by
    rw [triple]
    ext t
    simp only [mem_erase, mem_insert, mem_singleton]
    aesop
  have aq : val (v 0) Q = v 0 x + v 0 y + v 0 z := by
    rw [triple]
    simp [val,xy,xz,yz,add_assoc]
  have a₂ : b < val (v 0) ((Q.erase x).erase y) + v 0 f := by
    rw [hZ]
    simp only [val,sum_singleton]
    linarith
  have hP := val_erase_le (v 2) (fun g => (hp 2 g).le) p P pP
  have middle : v 2 y + v 2 z < val (v 2) P + v 2 y := by linarith
  have c₁' : val (v 2) (F.erase f) + v 2 x ≤ val (v 2) P + v 2 y :=
    c₁.trans middle.le
  have cz : val (v 2) ((Q.erase x).erase y) ≤ val (v 2) P + v 2 y := by
    rw [hZ,show val (v 2) {z} = v 2 z by simp [val]]
    linarith [hp 2 y]
  obtain ⟨w,hw,bad⟩ := shadow_mixed_veto v hp max F P Q old f x y
    fF xQ yQ xy a₁ a₂ c₁' cz
  rw [hZ] at hw bad
  have wz : w=z := mem_singleton.mp hw
  subst w
  simp at bad
  linarith

theorem shadow_rigid_width_four (v : Price) (hp : Positive v) {b : ℝ}
    (max : MaximalPotential v b) (F P Q : Finset G)
    (old : Full (![F,P,Q] : Bills)) (f p x y : G)
    (fF : f ∈ F) (pP : p ∈ P) (xQ : x ∈ Q) (yQ : y ∈ Q) (xy : x ≠ y)
    (wide : 3 ≤ Q.card) (floor : b = val (v 0) Q)
    (a₁ : b < val (v 0) (F.erase f) + v 0 x)
    (aFee : v 0 x + v 0 y < v 0 f)
    (c₁ : val (v 2) (F.erase f) + v 2 x ≤ val (v 2) (Q.erase x))
    (c₂ : val (v 2) (Q.erase x) < val (v 2) (P.erase p) + v 2 x)
    (cmin : v 2 x ≤ v 2 y)
    (cf : v 2 f ≤ val (v 2) (Q.erase x)) : 4 ≤ Q.card := by
  by_contra! h
  have card : Q.card=3 := by omega
  have yx : y ∈ Q.erase x := mem_erase.mpr ⟨xy.symm,yQ⟩
  have cz : ((Q.erase x).erase y).card=1 := by
    rw [card_erase_of_mem yx,card_erase_of_mem xQ,card]
  obtain ⟨z,zs⟩ := card_eq_one.mp cz
  have hz : z ∈ (Q.erase x).erase y := by rw [zs]; simp
  have xz : x≠z := (mem_erase.mp (mem_erase.mp hz).2).1.symm
  have yz : y≠z := (mem_erase.mp hz).1.symm
  have ey : Q.erase x = {y,z} := by
    rw [←insert_erase yx,zs]
  have qt : Q={x,y,z} := by
    rw [←insert_erase xQ,ey]
  have cv : val (v 2) (Q.erase x) = v 2 y + v 2 z := by
    rw [ey]
    simp [val,yz]
  rw [cv] at c₁ c₂ cf
  exact shadow_triple_impossible v hp max F P Q old f p x y z
    fF pP xy xz yz qt floor a₁ aFee c₁ c₂ cmin cf

theorem shadow_quartet_max_unaffordable (v : Price) (hp : Positive v)
    {b : ℝ} (max : MaximalPotential v b) (F P Q : Finset G)
    (old : Full (![F,P,Q] : Bills)) (f x y : G)
    (fF : f ∈ F) (xQ : x ∈ Q) (yQ : y ∈ Q) (xy : x ≠ y)
    (card : Q.card=4) (floor : b = val (v 0) Q)
    (a₁ : b < val (v 0) (F.erase f) + v 0 x)
    (cF : val (v 2) (F.erase f) ≤ val (v 2) P)
    (cZ : val (v 2) ((Q.erase x).erase y) ≤ val (v 2) P)
    (cf : v 2 f ≤ val (v 2) P)
    (top : ∀ t ∈ Q, v 2 t ≤ v 2 y) : v 0 f ≤ v 0 x + v 0 y := by
  by_contra! fee
  have yx : y ∈ Q.erase x := mem_erase.mpr ⟨xy.symm,yQ⟩
  have sum₁ := val_erase (v 0) x Q xQ
  have sum₂ := val_erase (v 0) y (Q.erase x) yx
  have a₂ : b < val (v 0) ((Q.erase x).erase y) + v 0 f := by linarith
  have c₁ : val (v 2) (F.erase f) + v 2 x ≤ val (v 2) P + v 2 y := by
    linarith [top x xQ]
  have cz : val (v 2) ((Q.erase x).erase y) ≤ val (v 2) P + v 2 y := by
    linarith [hp 2 y]
  obtain ⟨z,hz,bad⟩ := shadow_mixed_veto v hp max F P Q old f x y
    fF xQ yQ xy a₁ a₂ c₁ cz
  have one : (((Q.erase x).erase y).erase z).card=1 := by
    rw [card_erase_of_mem hz,card_erase_of_mem yx,card_erase_of_mem xQ,card]
  obtain ⟨w,ws⟩ := card_eq_one.mp one
  have wm : w ∈ ((Q.erase x).erase y).erase z := by rw [ws]; simp
  have wQ : w ∈ Q := (mem_erase.mp (mem_erase.mp (mem_erase.mp wm).2).2).2
  rw [ws,show val (v 2) {w} = v 2 w by simp [val]] at bad
  linarith [top w wQ]

end AllocationTheory.AllInventory
