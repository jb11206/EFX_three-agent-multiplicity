import MinimumMultiplicity.AllocationTheory.ChartCoseat

namespace AllocationTheory.AllInventory
open Finset
open AllocationTheory.ManyCrossing (CrossFamily)
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

def namedCut (i j _o : Agent) (F U V : Finset G) : Bills :=
  fun a => if a=i then F else if a=j then U else V

theorem namedCut_rows (i j o : Agent) (ij : i≠j) (io : i≠o) (jo : j≠o)
    (F U V : Finset G) :
    namedCut i j o F U V i=F ∧ namedCut i j o F U V j=U ∧ namedCut i j o F U V o=V := by
  simp [namedCut,ij.symm,io.symm,jo.symm]

theorem namedCut_full (i j o : Agent) (ij : i≠j) (io : i≠o) (jo : j≠o)
    (F U V : Finset G) (d : FloorTrim.Cut univ F U V) :
    Full (namedCut i j o F U V) := by
  let Z := namedCut i j o F U V
  have zr := namedCut_rows i j o ij io jo F U V
  refine ⟨fun _ => subset_univ _, ?_⟩
  intro g gu
  have cover : g∈F ∨ g∈U ∨ g∈V := by
    have := d.full.symm ▸ gu
    simpa [or_assoc] using this
  rcases cover with f | u | vv
  · refine ⟨i,by simpa only [zr.1] using f,?_⟩
    intro a ac
    by_cases h : a=i
    · exact h
    · by_cases h2 : a=j
      · exact False.elim (disjoint_left.mp d.fd f (by simpa only [h2,zr.2.1] using ac))
      · have e := only_third i j o a ij io jo h h2
        exact False.elim (disjoint_left.mp d.fe f (by simpa only [e,zr.2.2] using ac))
  · refine ⟨j,by simpa only [zr.2.1] using u,?_⟩
    intro a ac
    by_cases h : a=j
    · exact h
    · by_cases h2 : a=i
      · exact False.elim (disjoint_left.mp d.fd (by simpa only [h2,zr.1] using ac) u)
      · have e := only_third i j o a ij io jo h2 h
        exact False.elim (disjoint_left.mp d.de u (by simpa only [e,zr.2.2] using ac))
  · refine ⟨o,by simpa only [zr.2.2] using vv,?_⟩
    intro a ac
    by_cases h : a=i
    · exact False.elim (disjoint_left.mp d.fe (by simpa only [h,zr.1] using ac) vv)
    · by_cases h2 : a=j
      · exact False.elim (disjoint_left.mp d.de (by simpa only [h2,zr.2.1] using ac) vv)
      · exact only_third i j o a ij io jo h h2

theorem crossing_cut_full (F U V : Finset G)
    (d : Disjoint U V) (parts : U∪V=univ\F) : FloorTrim.Cut univ F U V := by
  have inU : U⊆univ\F := fun g h => parts ▸ mem_union_left V h
  have inV : V⊆univ\F := fun g h => parts ▸ mem_union_right U h
  refine ⟨disjoint_left.mpr (fun x f u => (mem_sdiff.mp (inU u)).2 f),
    disjoint_left.mpr (fun x f v => (mem_sdiff.mp (inV v)).2 f),d,?_⟩
  rw [union_assoc,parts]
  ext g
  by_cases hg : g∈F <;> simp [hg]

theorem crossing_supported_third (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (i j o : Agent)
    (ij : i≠j) (io : i≠o) (jo : j≠o)
    (F U V : Finset G)
    (hold : b i≤val (v i) F)
    (cut : FloorTrim.Cut univ F U V)
    (payJ : ∀ g∈F, val (v j) (F.erase g)≤val (v j) U)
    (payO : ∀ g∈F, val (v o) (F.erase g)≤val (v o) V)
    (crossJ : ManyCrossing.Pays (v j) U V) (crossO : ManyCrossing.Pays (v o) V U)
    (outside : ∀ T, AtCoseat X Y F T → ¬T⊆U ∧ ¬T⊆V)
    (appears : OldCatalogue X Y F) : False := by
  let Z := namedCut i j o F U V
  have zr := namedCut_rows i j o ij io jo F U V
  have zi : Z i=F := zr.1
  have zj : Z j=U := zr.2.1
  have zo : Z o=V := zr.2.2
  have zf : Full Z := namedCut_full i j o ij io jo F U V cut
  have J : Accepts v j Z j := by
    apply foreign_test_acceptance v c.pos Z j j
    intro a aj g hg
    by_cases ai : a=i
    · simpa only [ai,zi,zj] using payJ g (by simpa only [ai,zi] using hg)
    · have ao := only_third i j o a ij io jo ai aj
      simpa only [ao,zj,zo,ManyCrossing.cash,val] using crossJ g (by simpa only [ao,zo] using hg)
  have O : Accepts v o Z o := by
    apply foreign_test_acceptance v c.pos Z o o
    intro a ao g hg
    by_cases ai : a=i
    · simpa only [ai,zi,zo] using payO g (by simpa only [ai,zi] using hg)
    · have aj := only_third i o j a io ij jo.symm ai ao
      simpa only [aj,zj,zo,ManyCrossing.cash,val] using crossO g (by simpa only [aj,zj] using hg)
  have common (eq : X i=Y i) : AtCoseat X Y F (X i) := by
    rcases appears with ⟨a,ha⟩ | ⟨a,ha⟩
    · exact Or.inl ⟨⟨a,ha.symm⟩,⟨i,rfl⟩⟩
    · exact Or.inr ⟨⟨a,ha.symm⟩,⟨i,eq.symm⟩⟩
  have nov : Z≠X ∧ Z≠Y := by
    constructor <;> intro eq
    · rw [eq] at zi zj
      exact (outside U (Or.inl ⟨⟨i,zi⟩,⟨j,zj⟩⟩)).1 (subset_refl _)
    · rw [eq] at zi zj
      exact (outside U (Or.inr ⟨⟨i,zi⟩,⟨j,zj⟩⟩)).1 (subset_refl _)
  rcases eq_or_lt_of_le hold with ef | hi
  · have guardU : val (v i) (Z j)≤b i := by
      refine exact_old_coseat_guard v c i j o ij io jo Z zf (by simpa only [zi] using ef.symm) ?_ O ?_
      · by_cases h : X i=Y i
        · exact Or.inr (by simpa only [zj] using (outside _ (common h)).1)
        · exact Or.inl h
      · intro T ts known
        exact False.elim ((outside T (by simpa only [zi] using known)).1
          (by simpa only [zj] using ts))
    have guardV : val (v i) (Z o)≤b i := by
      refine exact_old_coseat_guard v c i o j io ij jo.symm Z zf (by simpa only [zi] using ef.symm) ?_ J ?_
      · by_cases h : X i=Y i
        · exact Or.inr (by simpa only [zo] using (outside _ (common h)).2)
        · exact Or.inl h
      · intro T ts known
        exact False.elim ((outside T (by simpa only [zi] using known)).2
          (by simpa only [zo] using ts))
    apply no_complete_other v c Z zf nov.1 nov.2
    intro a
    by_cases ai : a=i
    · subst a
      apply foreign_test_acceptance v c.pos Z i i
      intro q qi g gg
      have ql : val (v i) (Z q)≤b i := by
        by_cases qj : q=j
        · simpa only [qj] using guardU
        · have qo := only_third i j o q ij io jo qi qj
          simpa only [qo] using guardV
      exact (val_erase_le (v i) (fun t => (c.pos i t).le) g (Z q) gg).trans
        (ql.trans (by simpa only [zi] using hold))
    · by_cases aj : a=j
      · simpa only [aj] using J
      · have ao := only_third i j o a ij io jo ai aj
        simpa only [ao] using O
  · apply no_strict_bank_other v c i Z zf nov.1 nov.2 (by simpa only [zi] using hi)
    intro a ai
    by_cases aj : a=j
    · simpa only [aj] using J
    · have ao := only_third i j o a ij io jo ai aj
      simpa only [ao] using O

end AllocationTheory.AllInventory

namespace AllocationTheory.AllInventory
open Finset
open AllocationTheory.ManyCrossing (CrossFamily)
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

def CoveredCoSeats (X Y : Bills) (F : Finset G) (old : Finset (Finset G × Finset G)) : Prop :=
  ∀ T, AtCoseat X Y F T → T=F ∨ ∃ s∈old,T=s.1 ∨ T=s.2

theorem crossing_has_no_coseat {X Y : Bills} {F U V : Finset G}
    {old : Finset (Finset G × Finset G)} (positive : F.Nonempty)
    (cut : CrossFamily (univ\F) old U V)
    (catalogue : CoveredCoSeats X Y F old) :
    ∀ T, AtCoseat X Y F T → ¬T⊆U ∧ ¬T⊆V := by
  intro T coseat
  rcases catalogue T coseat with h | ⟨s,hs,rfl | rfl⟩
  · subst T
    have full := crossing_cut_full F U V cut.separate cut.full
    obtain ⟨g,hg⟩ := positive
    exact ⟨fun h => disjoint_left.mp full.fd hg (h hg),fun h => disjoint_left.mp full.fe hg (h hg)⟩
  · exact ⟨(cut.no_old_containment s hs).1,(cut.no_old_containment s hs).2.1⟩
  · exact ⟨(cut.no_old_containment s hs).2.2.1,(cut.no_old_containment s hs).2.2.2⟩

theorem half_floor_from_two_parts (w : G → ℝ) (F L R : Finset G)
    (cut : FloorTrim.Cut univ F L R) (sub : ∀ g∈F, val w (F.erase g)≤min (val w L) (val w R)) :
    ∀ g∈F, val w (F.erase g)+val w (F.erase g)≤val w (univ\F) := by
  have parts : L∪R=univ\F := by
    ext x
    simp only [mem_union,mem_sdiff,mem_univ,true_and]
    constructor
    · rintro(h|h)
      · exact fun f => disjoint_left.mp cut.fd f h
      · exact fun f => disjoint_left.mp cut.fe f h
    · intro h
      have m : x∈F∪L∪R := by rw [cut.full]; exact mem_univ _
      simp only [mem_union] at m
      tauto
  intro g gF
  have v := sub g gF
  have p := v.trans (min_le_left _ _)
  have q := v.trans (min_le_right _ _)
  rw [←parts]
  change val w (F.erase g)+val w (F.erase g)≤∑ x∈L∪R,w x
  rw [sum_union cut.de]
  exact add_le_add p q

theorem crossing_scalar_ticket (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (i j o : Agent)
    (ij : i≠j) (io : i≠o) (jo : j≠o)
    (F D E L R : Finset G) (fn : F.Nonempty)
    (old : Finset (Finset G × Finset G))
    (cross : CrossFamily (univ\F) old D E)
    (cat : CoveredCoSeats X Y F old) (appears : OldCatalogue X Y F)
    (hold : b i≤val (v i) F)
    (divider : ∀ g∈F, val (v j) (F.erase g)≤min (val (v j) D) (val (v j) E))
    (fairD : ManyCrossing.Pays (v j) D E) (fairE : ManyCrossing.Pays (v j) E D)
    (chooserStock : FloorTrim.Cut univ F L R)
    (chooser : ∀ g∈F, val (v o) (F.erase g)≤min (val (v o) L) (val (v o) R)) : False := by
  have total : val (v o) (univ\F)=val (v o) D+val (v o) E := by
    rw [←cross.full]
    exact sum_union cross.separate
  have chooserHalf := half_floor_from_two_parts (v o) F L R chooserStock chooser
  have impl (U V : Finset G) (start : CrossFamily (univ\F) old U V)
      (bankPaid : ∀ g∈F, val (v j) (F.erase g)≤val (v j) U)
      (fair : ManyCrossing.Pays (v j) U V)
      (sum : val (v o) (univ\F)=val (v o) U+val (v o) V)
      (choice : val (v o) U≤val (v o) V) : False := by
    have ch (g : G) (hg : g∈F) : val (v o) (F.erase g)≤val (v o) V := by
      have h := chooserHalf g hg
      rw [sum] at h
      linarith
    have pay : ManyCrossing.Pays (v o) V U := by
      intro g hg
      exact (val_erase_le (v o) (fun u=>(c.pos o u).le) g U hg).trans choice
    exact crossing_supported_third v c i j o ij io jo F U V hold
      (crossing_cut_full F U V start.separate start.full) bankPaid ch fair pay
      (crossing_has_no_coseat fn start cat) appears
  by_cases order : val (v o) D≤val (v o) E
  · exact impl D E cross (fun g hg => (divider g hg).trans (min_le_left _ _)) fairD total order
  · exact impl E D cross.swap (fun g hg => (divider g hg).trans (min_le_right _ _)) fairE
      (by rw [total,add_comm]) (le_of_not_ge order)

def crossingHeadSet (F : Finset G) (old : Finset (Finset G × Finset G)) : Finset (Finset G) :=
  F.image F.erase ∪ old.biUnion (fun p => p.1.image p.1.erase ∪ p.2.image p.2.erase)

theorem crossing_balance_ticket (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (i j o : Agent)
    (ij : i≠j) (io : i≠o) (jo : j≠o)
    (F D E L R : Finset G) (fn : F.Nonempty)
    (old : Finset (Finset G × Finset G))
    (cross : CrossFamily (univ\F) old D E)
    (cat : CoveredCoSeats X Y F old) (appears : OldCatalogue X Y F)
    (cover : ∀ T∈old,T.1∪T.2=univ\F)
    (hold : b i≤val (v i) F)
    (above : ∀ T∈crossingHeadSet F old, val (v j) T<min (val (v j) D) (val (v j) E))
    (chooserStock : FloorTrim.Cut univ F L R)
    (chooser : ∀ g∈F, val (v o) (F.erase g)≤min (val (v o) L) (val (v o) R)) : False := by
  let heads := crossingHeadSet F old
  have headNonempty : heads.Nonempty := by
    obtain ⟨g,gf⟩ := fn
    exact ⟨F.erase g,mem_union_left _ (mem_image_of_mem _ gf)⟩
  obtain ⟨T,Tin,best⟩ := exists_max_image heads (val (v j)) headNonempty
  have ts := above T Tin
  have hdiv : ∀ Q∈old,
      (∀ g∈Q.1,val (v j) (Q.1.erase g)≤val (v j) T) ∧
      (∀ g∈Q.2,val (v j) (Q.2.erase g)≤val (v j) T) := by
    intro Q qin
    constructor
    · intro g gq
      exact best _ (mem_union_right _ (mem_biUnion.mpr ⟨Q,qin,mem_union_left _ (mem_image_of_mem _ gq)⟩))
    · intro g gq
      exact best _ (mem_union_right _ (mem_biUnion.mpr ⟨Q,qin,mem_union_right _ (mem_image_of_mem _ gq)⟩))
  obtain ⟨U,V,fold,u,v0,d,e⟩ := ManyCrossing.balance (v j) (c.pos j) (univ\F) D E old
    cross (val (v j) T) (lt_of_lt_of_le ts (min_le_left _ _)) (lt_of_lt_of_le ts (min_le_right _ _))
    cover hdiv
  have pay : ∀ g∈F,val (v j) (F.erase g)≤min (val (v j) U) (val (v j) V) := by
    intro g gf
    have l := best (F.erase g) (mem_union_left _ (mem_image_of_mem _ gf))
    exact l.trans (le_min u.le v0.le)
  exact crossing_scalar_ticket v c i j o ij io jo F U V L R fn old fold cat appears hold pay d e chooserStock chooser

end AllocationTheory.AllInventory
