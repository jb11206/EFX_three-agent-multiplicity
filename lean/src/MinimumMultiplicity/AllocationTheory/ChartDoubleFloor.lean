import MinimumMultiplicity.AllocationTheory.RigidLeaf
import MinimumMultiplicity.AllocationTheory.ChartCrossing

namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

def TwoCutAccepts (w : G → ℝ) (F U V : Finset G) : Prop :=
  (∀ g∈F, val w (F.erase g)≤min (val w U) (val w V)) ∧
  ManyCrossing.Pays w U V ∧ ManyCrossing.Pays w V U

private theorem completion_divider (v : Price) (p : Positive v)
    (j o : Agent) (F D E L R : Finset G)
    (cutD : FloorTrim.Cut univ F D E) (cutL : FloorTrim.Cut univ F L R)
    (nd : D.Nonempty) (ne : E.Nonempty)
    (feeD : ∀ g∈F,val (v j) (F.erase g)≤min (val (v j) D) (val (v j) E))
    (feeO : ∀ g∈F,val (v o) (F.erase g)≤min (val (v o) L) (val (v o) R)) :
    ∃ U V,FloorTrim.Cut univ F U V ∧ TwoCutAccepts (v j) F U V ∧
             (∀ g∈F,val (v o) (F.erase g)≤val (v o) V) ∧ ManyCrossing.Pays (v o) V U := by
  let S : Finset G := univ\F
  have ds : D⊆S := fun t h => mem_sdiff.mpr ⟨mem_univ _,fun f=>disjoint_left.mp cutD.fd f h⟩
  have es : E=S\D := by
    ext x; simp only [S,mem_sdiff,mem_univ,true_and]
    constructor
    · intro h
      exact ⟨fun f=>disjoint_left.mp cutD.fe f h,fun d=>disjoint_left.mp cutD.de d h⟩
    · rintro ⟨nf,nd⟩
      have m : x∈F∪D∪E := by rw [cutD.full]; exact mem_univ _
      simp only [mem_union] at m
      tauto
  have n : (S\D).Nonempty := es ▸ ne
  obtain ⟨U,us,un,uc,hu,hv,uv,vu⟩ :=
    TwoRow.balance (v j) (fun g=>(p j g).le) S D ds nd n
  let V := S\U
  have split : U∪V=S := by
    apply subset_antisymm (union_subset us sdiff_subset)
    intro g hg
    by_cases inside : g∈U
    · exact mem_union_left _ inside
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hg,inside⟩)
  have pd : Disjoint U V := disjoint_left.mpr (fun x u h=>(mem_sdiff.mp h).2 u)
  have cut : FloorTrim.Cut univ F U V := crossing_cut_full F U V pd split
  have co : ∀ g∈F,val (v j) (F.erase g)≤min (val (v j) U) (val (v j) V) := by
    intro g gf
    have rr := feeD g gf
    rw [es] at rr
    exact rr.trans (le_min hu hv)
  have halves := half_floor_from_two_parts (v o) F L R cutL feeO
  have together : val (v o) (univ\F)=val (v o) U+val (v o) V := by
    change val (v o) S = _
    rw [←split]
    exact sum_union pd
  have chooser (P Q : Finset G) (yes : val (v o) P≤val (v o) Q)
      (sum : val (v o) (univ\F)=val (v o) P+val (v o) Q) :
      (∀ g∈F,val (v o) (F.erase g)≤val (v o) Q) ∧ ManyCrossing.Pays (v o) Q P := by
    refine ⟨?_,fun g h => (val_erase_le (v o) (fun x=>(p o x).le) g P h).trans yes⟩
    intro g hg
    have ha := halves g hg
    rw [sum] at ha
    linarith
  by_cases le : val (v o) U≤val (v o) V
  · exact ⟨U,V,cut,⟨co,uv,vu⟩,chooser U V le together⟩
  · have cut' : FloorTrim.Cut univ F V U := crossing_cut_full F V U pd.symm
      (by rw [union_comm]; exact split)
    have co' : ∀ g∈F,val (v j) (F.erase g)≤min (val (v j) V) (val (v j) U) :=
      fun g gg=>by rw [min_comm]; exact co g gg
    exact ⟨V,U,cut',⟨co',vu,uv⟩,chooser V U (le_of_not_ge le) (together.trans (add_comm _ _))⟩

private theorem named_outsider_paid (v : Price) (p : Positive v)
    (i j o : Agent) (ij : i≠j) (io : i≠o) (jo : j≠o)
    (F U V : Finset G) (fee : ∀ g∈F,val (v j) (F.erase g)≤val (v j) U)
    (cross : ManyCrossing.Pays (v j) U V) :
    Accepts v j (namedCut i j o F U V) j := by
  let Z := namedCut i j o F U V
  have pz := namedCut_rows i j o ij io jo F U V
  have zi : Z i=F := pz.1
  have zj : Z j=U := pz.2.1
  have zo : Z o=V := pz.2.2
  apply foreign_test_acceptance v p Z j j
  intro a aj g gh
  by_cases ai : a=i
  · subst a
    rw [zi,zj]
    exact fee g (zi ▸ gh)
  · have ao := only_third i j o a ij io jo ai aj
    subst a
    rw [zo,zj]
    exact cross g (zo ▸ gh)

theorem strict_bank_double_floor (v : Price) {b : Agent → ℝ} {X Y : Bills}
    (c : QuotePair v b X Y) (i j o : Agent)
    (ij : i≠j) (io : i≠o) (jo : j≠o)
    (F D E L R : Finset G)
    (hold : b i<val (v i) F)
    (cutD : FloorTrim.Cut univ F D E) (cutL : FloorTrim.Cut univ F L R)
    (nd : D.Nonempty) (ne : E.Nonempty) (nl : L.Nonempty) (nr : R.Nonempty)
    (feeD : ∀ g∈F,val (v j) (F.erase g)≤min (val (v j) D) (val (v j) E))
    (feeL : ∀ g∈F,val (v o) (F.erase g)≤min (val (v o) L) (val (v o) R))
    (fresh : X i≠F ∨ Y i≠F) : False := by
  obtain ⟨U,V,cut,div,choose,payC⟩ := completion_divider v c.pos j o F D E L R cutD cutL nd ne feeD feeL
  obtain ⟨W,T,cut',div',choose',payC'⟩ := completion_divider v c.pos o j F L R D E cutL cutD nl nr feeL feeD
  have finish (A B : Finset G) (full : FloorTrim.Cut univ F A B)
      (frJ : ∀ g∈F,val (v j) (F.erase g)≤val (v j) A)
      (frO : ∀ g∈F,val (v o) (F.erase g)≤val (v o) B)
      (prJ : ManyCrossing.Pays (v j) A B) (prO : ManyCrossing.Pays (v o) B A) :
      Full (namedCut i j o F A B) ∧ EFX v (namedCut i j o F A B) := by
    let Z := namedCut i j o F A B
    have coef := namedCut_rows i j o ij io jo F A B
    have hZ : Full Z := namedCut_full i j o ij io jo F A B full
    have je := named_outsider_paid v c.pos i j o ij io jo F A B frJ prJ
    have oe := named_outsider_paid v c.pos i o j io ij jo.symm F B A frO prO
    have sw : namedCut i o j F B A=Z := by
      funext a
      by_cases ai : a=i
      · subst a; simp [Z,namedCut]
      · by_cases ao : a=o
        · subst a; simp [Z,namedCut,io.symm,jo.symm]
        · have aj := only_third i o j a io ij jo.symm ai ao
          subst a; simp [Z,namedCut,ij.symm,jo]
    refine ⟨hZ,strict_receipt v c.pos i (c.max i) Z hZ ?_ (by change b i<val (v i) (Z i); rw [show Z i=F from coef.1]; exact hold)⟩
    intro u un
    by_cases uj : u=j
    · simpa only [uj] using je
    · have uo := only_third i j o u ij io jo un uj
      simpa only [uo,sw] using oe
  have swapCut (A B : Finset G) (cut0 : FloorTrim.Cut univ F A B) : FloorTrim.Cut univ F B A :=
    ⟨cut0.fe,cut0.fd,cut0.de.symm,by rw [union_assoc,union_comm B A,←union_assoc]; exact cut0.full⟩
  let Z := namedCut i j o F U V
  let Z' := namedCut i j o F T W
  have ez := finish U V cut (fun g hg=>(div.1 g hg).trans (min_le_left _ _)) choose div.2.1 payC
  have ez' := finish T W (swapCut W T cut') choose'
    (fun g hg=>(div'.1 g hg).trans (min_le_left _ _)) payC' div'.2.1
  have uniq (P Q : Bills) (pF : Full P) (pE : EFX v P) (qF : Full Q) (qE : EFX v Q)
      (pi : P i=F) (qi : Q i=F) : P=Q := by
    rcases c.exclusive P pF pE with e | e <;> rcases c.exclusive Q qF qE with h | h
    · exact e.trans h.symm
    · exact False.elim (fresh.elim (fun t=>t (e ▸ pi)) (fun t=>t (h ▸ qi)))
    · exact False.elim (fresh.elim (fun t=>t (h ▸ qi)) (fun t=>t (e ▸ pi)))
    · exact e.trans h.symm
  have zr := namedCut_rows i j o ij io jo F U V
  have zr' := namedCut_rows i j o ij io jo F T W
  have ez0 : Z=Z' := uniq Z Z' ez.1 ez.2 ez'.1 ez'.2 zr.1 zr'.1
  have ut : U=T := zr.2.1.symm.trans ((congrFun ez0 j).trans zr'.2.1)
  have vw : V=W := zr.2.2.symm.trans ((congrFun ez0 o).trans zr'.2.2)
  have rotated := finish V U (swapCut U V cut) (fun g hg=>(div.1 g hg).trans (min_le_right _ _))
      (fun g hg=>by rw [ut]; exact (div'.1 g hg).trans (min_le_right _ _))
      div.2.2 (by rw [ut,vw]; exact div'.2.2)
  have zrot : Z=namedCut i j o F V U := uniq Z _ ez.1 ez.2 rotated.1 rotated.2 zr.1
    (namedCut_rows i j o ij io jo F V U).1
  have notSame := receipt_injective v c.pos Z ez.1 ez.2
  have collide : Z j=Z o := by
    have je := congrFun zrot j
    exact je.trans ((namedCut_rows i j o ij io jo F V U).2.1.trans zr.2.2.symm)
  exact jo (notSame collide)

end AllocationTheory.AllInventory

namespace AllocationTheory.AllInventory
open Finset
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

theorem strict_unique_bank_refuses_two_floor_cut (v : Price) {b : Agent → ℝ}
    {X Y : Bills} (c : QuotePair v b X Y) (i j o : Agent)
    (ij : i≠j) (io : i≠o) (jo : j≠o)
    (move : X i≠Y i) (hi : b i<val (v i) (X i))
    (chooser : Accepts v o X j) (reject : ¬Accepts v j X o)
    (D E : Finset G) (d0 : D.Nonempty) (e0 : E.Nonempty)
    (cut : FloorTrim.Cut univ (X i) D E)
    (fees : ∀ g∈X i, val (v j) ((X i).erase g)≤min (val (v j) D) (val (v j) E)) :
    False := by
  let F := X i
  have two : ∀ g∈F, val (v o) (F.erase g)≤min (val (v o) (X j)) (val (v o) (X o)) :=
    fun g hg => le_min (chooser i g hg) (c.fairX o i g hg)
  obtain ⟨U,V,fc,fa,cb,oa⟩ :=
    completion_divider v c.pos j o F D E (X j) (X o) cut
      (full_named_cut X c.fullX i j o ij io jo) d0 e0 fees two
  let Z := namedCut i j o F U V
  have zs := namedCut_rows i j o ij io jo F U V
  have zi : Z i=F := zs.1
  have zj : Z j=U := zs.2.1
  have zo : Z o=V := zs.2.2
  have zf : Full Z := namedCut_full i j o ij io jo F U V fc
  have atJ : Accepts v j Z j :=
    named_outsider_paid v c.pos i j o ij io jo F U V
      (fun g hg => (fa.1 g hg).trans (min_le_left _ _)) fa.2.1
  have atO : Accepts v o Z o := by
    apply foreign_test_acceptance v c.pos Z o o
    intro a ao g hg
    by_cases h : a=i
    · subst a
      rw [zi,zo]
      exact cb g (zi ▸ hg)
    · have aj := only_third i o j a io ij jo.symm h ao
      subst a
      rw [zj,zo]
      exact oa g (zj ▸ hg)
  have fair : EFX v Z := by
    apply strict_receipt v c.pos i (c.max i) Z zf _ (by rw [zi]; exact hi)
    intro a ai
    by_cases aj : a=j
    · subst a; exact atJ
    · have ao := only_third i j o a ij io jo ai aj
      subst a; exact atO
  have eq : Z=X :=
    (c.exclusive Z zf fair).resolve_right (fun e => move (zi.symm.trans (congrFun e i)))
  have bo : Accepts v j Z o := by
    apply foreign_test_acceptance v c.pos Z j o
    intro a ao g hg
    by_cases ai : a=i
    · subst a
      rw [zi,zo]
      exact (fa.1 g (zi ▸ hg)).trans (min_le_right _ _)
    · have aj := only_third i o j a io ij jo.symm ai ao
      subst a
      rw [zj,zo]
      exact fa.2.2 g (zj ▸ hg)
  exact reject (eq ▸ bo)

theorem strict_unique_bank_forbids_dear_divider_head (v : Price) {b : Agent → ℝ}
    {X Y : Bills} (c : QuotePair v b X Y) (i j o : Agent)
    (ij : i≠j) (io : i≠o) (jo : j≠o)
    (move : X i≠Y i) (hi : b i<val (v i) (X i))
    (chooser : Accepts v o X j) (reject : ¬Accepts v j X o)
    (g : G) (hg : g∈X j) (left : ((X j).erase g).Nonempty)
    {H : ℝ} (head : MaxPhysicalHead (v j) (X i) H) :
    val (v j) ((X j).erase g)<H := by
  by_contra! h
  let F := X i
  let D := (X j).erase g
  let E := insert g (X o)
  have gne : g∉X o := fun h => disjoint_left.mp (full_disjoint X c.fullX jo) hg h
  have cut : FloorTrim.Cut univ F D E := by
    have old := full_named_cut X c.fullX i j o ij io jo
    have fd : Disjoint F D := old.fd.mono_right (erase_subset _ _)
    have fe : Disjoint F E := disjoint_left.mpr (fun x xi xe => by
      rcases mem_insert.mp xe with eq | inside
      · subst x
        exact disjoint_left.mp old.fd xi hg
      · exact disjoint_left.mp old.fe xi inside)
    have de : Disjoint D E := disjoint_left.mpr (fun x xd xe => by
      rcases mem_insert.mp xe with eq | inside
      · exact (mem_erase.mp xd).1 eq
      · exact disjoint_left.mp old.de (mem_of_mem_erase xd) inside)
    refine ⟨fd,fe,de,?_⟩
    rw [←old.full]
    ext x; simp only [mem_union]
    constructor
    · rintro ((kf|d)|e)
      · exact Or.inl (Or.inl kf)
      · exact Or.inl (Or.inr (mem_of_mem_erase d))
      · rcases mem_insert.mp e with eq | side
        · exact Or.inl (Or.inr (eq.symm ▸ hg))
        · exact Or.inr side
    · rintro ((kf|d)|e)
      · exact Or.inl (Or.inl kf)
      · by_cases eq : x=g
        · exact Or.inr (mem_insert.mpr (Or.inl eq))
        · exact Or.inl (Or.inr (mem_erase.mpr ⟨eq,d⟩))
      · exact Or.inr (mem_insert_of_mem e)
  have less : val (v j) E<H := by
    by_contra! upper
    exact strict_unique_bank_refuses_two_floor_cut v c i j o ij io jo move hi chooser reject
      D E left (insert_nonempty _ _) cut
      (fun z hz => (head.2 z hz).trans (le_min h upper))
  let Z := namedCut i j o F D E
  have r := namedCut_rows i j o ij io jo F D E
  have zi : Z i=F := r.1
  have zj : Z j=D := r.2.1
  have zo : Z o=E := r.2.2
  have zf : Full Z := namedCut_full i j o ij io jo F D E cut
  have paid_j : Accepts v j Z j := by
    apply foreign_test_acceptance v c.pos Z j j
    intro a aj t ht
    by_cases ai : a=i
    · subst a
      rw [zi,zj]
      exact (head.2 t (show t∈F from zi ▸ ht)).trans h
    · have ao := only_third i j o a ij io jo ai aj
      subst a
      rw [zo,zj]
      exact (val_erase_le (v j) (fun u=>(c.pos j u).le) t E (zo ▸ ht)).trans (less.le.trans h)
  have paid_o : Accepts v o Z o := by
    have gain := val_mono (v o) (fun x=>(c.pos o x).le)
      (subset_insert g (X o))
    apply foreign_test_acceptance v c.pos Z o o
    intro a ao t ht
    by_cases ai : a=i
    · subst a
      rw [zi,zo]
      exact (c.fairX o i t (show t∈F from zi ▸ ht)).trans gain
    · have aj := only_third i o j a io ij jo.symm ai ao
      subst a
      have inside : t∈D := zj ▸ ht
      rw [zj,zo]
      exact (val_mono (v o) (fun u=>(c.pos o u).le)
        (erase_subset_erase t (erase_subset g (X j)))).trans
        ((c.fairX o j t (mem_of_mem_erase inside)).trans gain)
  apply no_strict_bank_other v c i Z zf
  · intro eq
    have atJ : X j=(X j).erase g := by simpa only [eq] using zj
    exact (notMem_erase _ _) (atJ ▸ hg)
  · intro eq
    exact move (zi.symm.trans (congrFun eq i))
  · rwa [zi]
  · intro a ai
    by_cases aj : a=j
    · subst a; exact paid_j
    · have ao := only_third i j o a ij io jo ai aj
      subst a; exact paid_o

end AllocationTheory.AllInventory
