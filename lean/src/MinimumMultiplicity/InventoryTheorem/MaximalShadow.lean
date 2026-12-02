import MinimumMultiplicity.AllocationTheory.DoubleBoardWidth
import MinimumMultiplicity.AllocationTheory.StableSeatAll

namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

private theorem collect_accepts (v : Price) (i : Agent) (X : Bills) (j : Agent)
    (hn : ∀ g, 0 ≤ v i g)
    (h : ∀ s ≠ j, ∀ g ∈ X s, val (v i) ((X s).erase g) ≤ val (v i) (X j)) :
    Accepts v i X j := by
  intro s g hg
  by_cases e : s=j
  · subst s
    exact val_erase_le _ hn _ _ hg
  · exact h s e g hg

theorem maximal_shadow_impossible
    (v : Price) (hp : Positive v) {bA bB : ℝ}
    (ma : MaximalPotential v bA)
    (mb : MaximalPotential (rowPrice (Equiv.swap 0 1) v) bB)
    (F P Q : Finset G) (old : Full (![F,P,Q] : Bills)) (f : G) (fF : f∈F)
    (eA : bA = val (v 0) Q) (eB : bB = val (v 1) P)
    (cashA : val (v 0) (F.erase f) ≤ bA)
    (domA : ∀ t∈Q, val (v 0) (Q.erase t) < val (v 0) (F.erase f))
    (cashC : val (v 2) (F.erase f) ≤ val (v 2) P)
    (domC : ∀ t∈Q, val (v 2) (Q.erase t) ≤ val (v 2) P + v 2 t)
    (seed : ∃ R : Finset G, R⊆Q ∧ 2≤R.card ∧ val (v 0) R < v 0 f) : False := by
  classical
  let S := Q.powerset.filter (fun R => 2 ≤ R.card ∧ val (v 0) R < v 0 f)
  have sn : S.Nonempty := by
    obtain ⟨R,rq,rc,rv⟩ := seed
    exact ⟨R,mem_filter.mpr ⟨mem_powerset.mpr rq,rc,rv⟩⟩
  obtain ⟨R,rs,rmax⟩ := exists_max_image S (fun R : Finset G => R.card) sn
  obtain ⟨rq,rc,rv⟩ := (mem_filter.mp rs : R ∈ Q.powerset ∧ 2≤R.card ∧ val (v 0) R < v 0 f)
  have rQ := mem_powerset.mp rq
  have rne : R.Nonempty := card_pos.mp (by omega)
  obtain ⟨t,ht,tm⟩ := exists_min_image R (v 2) rne
  let D := R.erase t
  let Z := Q \ R
  let U := insert t (F.erase f)
  let V := P ∪ D
  let W := insert f Z
  have dt : Disjoint R Z := disjoint_left.mpr (by intro g a b; exact (mem_sdiff.mp b).2 a)
  have dR : D ⊆ R := erase_subset _ _
  have dQ : D ⊆ Q := dR.trans rQ
  have zQ : Z ⊆ Q := sdiff_subset
  have tq := rQ ht
  have right : R ∪ Z = Q := by
    ext g
    simp only [Z,mem_union,mem_sdiff]
    exact ⟨fun h => h.elim (fun a => rQ a) And.left, fun h => if e:g∈R then Or.inl e else Or.inr ⟨h,e⟩⟩
  have split (i : Agent) : val (v i) Q = val (v i) R + val (v i) Z := by
    rw [←right,val_union _ _ _ dt]
  have fq : Disjoint F Q := full_disjoint _ old (i:=0) (j:=2) (by decide)
  have pq : Disjoint P Q := full_disjoint _ old (i:=1) (j:=2) (by decide)
  have fp : Disjoint F P := full_disjoint _ old (i:=0) (j:=1) (by decide)
  have inn (i : Agent) : ∀ g, 0 ≤ v i g := fun g => (hp i g).le
  have pd : Disjoint P D := disjoint_left.mpr (by intro g a b; exact disjoint_left.mp pq a (dQ b))
  have tf : t ∉ F.erase f := fun e => disjoint_left.mp fq (mem_of_mem_erase e) tq
  have fz : f ∉ Z := fun e => disjoint_left.mp fq fF (zQ e)
  have vu (i : Agent) : val (v i) U = v i t + val (v i) (F.erase f) := val_insert _ _ _ tf
  have vv (i : Agent) : val (v i) V = val (v i) P + val (v i) D := val_union _ _ _ pd
  have vw (i : Agent) : val (v i) W = v i f + val (v i) Z := val_insert _ _ _ fz
  have dtmost : ∃ d ∈ D, v 2 t ≤ v 2 d := by
    have dpos : 0 < D.card := by
      have d' := card_erase_add_one (s:=R) ht
      change D.card + 1 = R.card at d'
      omega
    obtain ⟨d,hd⟩ := card_pos.mp dpos
    exact ⟨d,hd,tm d (dR hd)⟩
  obtain ⟨d,hd,td⟩ := dtmost
  have dv (i : Agent) : v i d ≤ val (v i) D := by
    have a := val_mono (v i) (inn i) (singleton_subset_iff.mpr hd)
    simpa only [val,sum_singleton] using a
  have bHigh : bB < val (v 1) V := by linarith [vv 1, dv 1,hp 1 d]
  have aU : bA < val (v 0) U := by linarith [domA t tq,val_erase (v 0) t Q tq,vu 0]
  have aW : bA < val (v 0) W := by linarith [split 0,vw 0]
  have cUV : val (v 2) U ≤ val (v 2) V := by linarith [vu 2,vv 2,dv 2]
  have cZV : val (v 2) Z ≤ val (v 2) V := by
    have sub : Z ⊆ Q.erase t := by
      intro g hg
      have n : g ≠ t := fun e => (mem_sdiff.mp hg).2 (e ▸ ht)
      exact mem_erase.mpr ⟨n,zQ hg⟩
    linarith [val_mono (v 2) (inn 2) sub,domC t tq,vv 2,dv 2]
  have fullUWV : Full (![U,W,V] : Bills) := by
    have pair (g : G) : g∈U ∨ g∈W ∨ g∈V := by
      obtain ⟨i,h,_⟩ := old.2 g (mem_univ _)
      fin_cases i
      · change g∈F at h
        by_cases e : g=f
        · exact Or.inr (Or.inl (mem_insert.mpr (Or.inl e)))
        · exact Or.inl (mem_insert.mpr (Or.inr (mem_erase.mpr ⟨e,h⟩)))
      · exact Or.inr (Or.inr (mem_union.mpr (Or.inl h)))
      · change g∈Q at h
        by_cases hr : g∈R
        · by_cases e : g=t
          · exact Or.inl (mem_insert.mpr (Or.inl e))
          · exact Or.inr (Or.inr (mem_union.mpr (Or.inr (mem_erase.mpr ⟨e,hr⟩))))
        · exact Or.inr (Or.inl (mem_insert.mpr (Or.inr (mem_sdiff.mpr ⟨h,hr⟩))))
    have fqd {g : G} (a : g∈F) (b : g∈Q) : False := disjoint_left.mp fq a b
    have fpd {g : G} (a : g∈F) (b : g∈P) : False := disjoint_left.mp fp a b
    have pqd {g : G} (a : g∈P) (b : g∈Q) : False := disjoint_left.mp pq a b
    refine full_three U W V (disjoint_left.mpr ?_) (disjoint_left.mpr ?_) (disjoint_left.mpr ?_) pair
    · intro g ug wg
      rcases mem_insert.mp ug with rfl | ue
      · rcases mem_insert.mp wg with e | q
        · exact fqd (e.symm ▸ fF) tq
        · exact (mem_sdiff.mp q).2 ht
      · rcases mem_insert.mp wg with e | q
        · exact (mem_erase.mp ue).1 e
        · exact fqd (mem_of_mem_erase ue) (zQ q)
    · intro g ug vg
      rcases mem_insert.mp ug with rfl | ue
      · rcases mem_union.mp vg with p | d
        · exact pqd p tq
        · exact (mem_erase.mp d).1 rfl
      · rcases mem_union.mp vg with p | d
        · exact fpd (mem_of_mem_erase ue) p
        · exact fqd (mem_of_mem_erase ue) (dQ d)
    · intro g wg vg
      rcases mem_insert.mp wg with rfl | q
      · rcases mem_union.mp vg with p | d
        · exact fpd fF p
        · exact fqd fF (dQ d)
      · rcases mem_union.mp vg with p | d
        · exact pqd p (zQ q)
        · exact (mem_sdiff.mp q).2 (dR d)
  have noBV : ¬Accepts v 1 ![U,W,V] 2 := fun ac =>
    outsider_two_high_cap v hp ma U W V fullUWV 1 (by decide) ac ⟨aU,aW⟩
  have noCV : ¬Accepts v 2 ![U,W,V] 2 := fun ac =>
    outsider_two_high_cap v hp ma U W V fullUWV 2 (by decide) ac ⟨aU,aW⟩
  have cWV : val (v 2) V < val (v 2) W := by
    unfold Accepts at noCV
    push Not at noCV
    obtain ⟨j,g,hg,hlt⟩ := noCV
    fin_cases j
    · exact False.elim ((not_lt_of_ge ((val_erase_le (v 2) (inn 2) g U hg).trans cUV)) hlt)
    · exact hlt.trans_le (val_erase_le (v 2) (inn 2) g W hg)
    · exact False.elim ((not_lt_of_ge (val_erase_le (v 2) (inn 2) g V hg)) hlt)
  have cW : Accepts v 2 ![U,W,V] 1 := by
    apply favorite_accepts v inn 2
    intro j
    fin_cases j
    · exact cUV.trans cWV.le
    · exact le_rfl
    · exact cWV.le
  let sw : Equiv.Perm Agent := Equiv.swap 1 2
  have eqFull : reorder (![U,W,V] : Bills) sw = ![U,V,W] := by
    funext j; fin_cases j <;> rfl
  have full : Full (![U,V,W] : Bills) := eqFull ▸ full_reorder _ fullUWV sw
  have cW' : Accepts v 2 ![U,V,W] 2 := by
    intro j g hg
    fin_cases j
    · exact cW 0 g hg
    · exact cW 2 g hg
    · exact cW 1 g hg
  have aV : val (v 0) V ≤ bA := by
    by_contra! above
    exact outsider_two_high_cap v hp ma U V W full 2 (by decide) cW' ⟨aU,above⟩
  have noA : ¬Accepts v 0 ![U,V,W] 0 := by
    intro a
    have bpay : RowPotential v 1 bB := mb
    have all : EFX v (![U,V,W] : Bills) := by
      apply strict_receipt v hp 1 bpay _ full ?_ bHigh
      intro j hj
      fin_cases j
      · exact a
      · exact False.elim (hj rfl)
      · exact cW'
    apply noBV
    intro j g hg
    fin_cases j
    · exact all 1 0 g hg
    · exact all 1 2 g hg
    · exact all 1 1 g hg
  unfold Accepts at noA
  push Not at noA
  obtain ⟨j,z,hz,bad⟩ := noA
  have exit (z : G) (hz : z∈W) (bad : val (v 0) U < val (v 0) (W.erase z)) : False := by
    have az : val (v 0) Z ≤ bA := (val_mono _ (inn 0) zQ).trans_eq eA.symm
    have zf : z≠f := by
      intro zf
      subst z
      rw [show W.erase f = Z from erase_insert fz] at bad
      exact (not_lt_of_ge az) (aU.trans bad)
    have zz := (mem_insert.mp hz).resolve_left zf
    have zn : z ∉ R := (mem_sdiff.mp zz).2
    have eq : W.erase z = insert f (Z.erase z) := by
      ext a; simp only [W,mem_erase,mem_insert]; aesop
    rw [eq,val_insert _ _ _ (fun h => fz (mem_of_mem_erase h)),vu 0] at bad
    have rz : val (v 0) (insert z R) < v 0 f := by
      rw [val_insert _ _ _ zn]
      linarith [split 0,val_erase (v 0) z Z zz,domA t tq,val_erase (v 0) t Q tq]
    have sub : insert z R ⊆ Q := insert_subset (zQ zz) rQ
    have cardEq : (insert z R).card = R.card+1 := card_insert_of_notMem zn
    have bigger := rmax (insert z R) (mem_filter.mpr ⟨mem_powerset.mpr sub,by omega,rz⟩)
    omega
  fin_cases j
  · exact (not_lt_of_ge (val_erase_le (v 0) (inn 0) z U hz)) bad
  · exact (not_lt_of_ge (val_erase_le (v 0) (inn 0) z V hz)) ((aV.trans_lt aU).trans bad)
  · exact exit z hz bad

end AllocationTheory.AllInventory
