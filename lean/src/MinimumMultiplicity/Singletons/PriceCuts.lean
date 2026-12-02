import MinimumMultiplicity.Singletons.StationaryMatched
import MinimumMultiplicity.AllocationTheory.FloorTrim
import MinimumMultiplicity.AllocationTheory.DividerTicket

namespace AllocationTheory.BareSpecial.Cuts
open AllocationTheory.AllInventory AllocationTheory.BareSpecial Finset
variable {k : Nat}
local notation "Gg" => Fin (k+3)
local notation "Pay" => (Agent → Gg → ℝ)
local notation "Bundles" => (Agent → Finset Gg)

theorem minimum_cut_le_maximal (v : Pay) (hp : Positive v) {b : ℝ} (max : MaximalPotential v b)
    (W : Bundles) (fw : Full W) : ∃ j, val (v 0) (W j)≤b := by
  by_contra! all
  obtain ⟨Y,ad,inc⟩ := rebalance_above v hp W fw b all
  obtain ⟨_,_,_,upper⟩ := max
  exact (not_lt_of_ge (upper Y ad)) inc

end AllocationTheory.BareSpecial.Cuts

namespace AllocationTheory.BareSpecial.Cuts
open AllocationTheory.AllInventory AllocationTheory.BareSpecial Finset
open Finset
open AllocationTheory.CrossingScalar (Pays)
open AllocationTheory.FloorTrim (Cut)
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

private theorem cutFull {F D E : Finset G} (c : Cut univ F D E) :
    Full (![F,D,E] : Bills) := by
  refine full_three F D E c.fd c.fe c.de ?_
  intro g
  have m : g ∈ F∪D∪E := by simp [c.full]
  rcases mem_union.mp m with h | h
  · rcases mem_union.mp h with f | d
    · exact Or.inl f
    · exact Or.inr (Or.inl d)
  · exact Or.inr (Or.inr h)

theorem trim_to_maximal_stock (v : Price) (p : Positive v) {b : ℝ}
    (max : MaximalPotential v b) (F D E : Finset G)
    (c : Cut univ F D E) (ef : val (v 0) F=b) (high : b<val (v 0) D)
    (j : Agent) (j0 : j≠0) (jf : Pays (v j) E F) (jd : Pays (v j) E D) :
    ∃ K R : Finset G, K⊆D ∧
      Admissible v (![F,K,R] : Bills) ∧ potential v (![F,K,R] : Bills)=b ∧
      b<val (v 0) K := by
  have up (F D E : Finset G) (ci : Cut univ F D E) :
      val (v 0) F≤b ∨ val (v 0) D≤b ∨ val (v 0) E≤b := by
    obtain ⟨t,ht⟩ := minimum_cut_le_maximal v p max _ (cutFull ci)
    fin_cases t
    · exact Or.inl ht
    · exact Or.inr (Or.inl ht)
    · exact Or.inr (Or.inr ht)
  obtain ⟨K,R,kd,cr,kh,fk,fr,kf,kr,rF,rK⟩ :=
    FloorTrim.trim (v 0) (v j) (p 0) (fun x => (p j x).le) univ F D E b c ef high up jf jd
  let T : Bills := ![F,K,R]
  have FullT : Full T := cutFull cr
  have aF : Accepts v 0 T 0 := by
    intro q g mem
    fin_cases q
    · exact val_erase_le (v 0) (fun x => (p 0 x).le) g F mem
    · exact fk g mem
    · exact fr g mem
  have aK : Accepts v 0 T 1 := by
    intro q g mem
    fin_cases q
    · exact kf g mem
    · exact val_erase_le (v 0) (fun x => (p 0 x).le) g K mem
    · exact kr g mem
  have ac : Accepts v j T 2 := by
    intro q g mem
    fin_cases q
    · exact rF g mem
    · exact rK g mem
    · exact val_erase_le (v j) (fun x => (p j x).le) g R mem
  have out : Accepts v 1 T 2 ∨ Accepts v 2 T 2 := by
    fin_cases j
    · exact False.elim (j0 rfl)
    · exact Or.inl ac
    · exact Or.inr ac
  change b < val (v 0) K at kh
  have pot : potential v T=b := by
    change min (val (v 0) F) (val (v 0) K)=b
    rw [ef,min_eq_left kh.le]
  exact ⟨K,R,kd,⟨FullT,aF,aK,out⟩,pot,kh⟩

end AllocationTheory.BareSpecial.Cuts

namespace AllocationTheory.BareSpecial.Cuts
open AllocationTheory.AllInventory AllocationTheory.BareSpecial Finset
open Finset
open AllocationTheory.CrossingScalar (Pays)
open AllocationTheory.FloorTrim (Cut)
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => Agent → G → ℝ
local notation "Stock" => Agent → Finset G

def Seen (X Y : Stock) (F : Finset G) : Prop :=
  ∃ Z : Stock, (Z=X ∨ Z=Y) ∧ ∃ i : Agent,Z i=F

def Link (X Y : Stock) (F U : Finset G) : Prop :=
  ∃ Z : Stock, (Z=X ∨ Z=Y) ∧ (∃ i : Agent,Z i=F) ∧
    (∃ j : Agent,Z j=U) ∧ (Z 0=F ∨ Z 0=U)

private theorem full_cut {F D E : Finset G} (c : Cut univ F D E) :
    Full (![F,D,E] : Stock) := by
  refine full_three F D E c.fd c.fe c.de ?_
  intro g
  have h : g∈F∪D∪E := by simp [c.full]
  simpa only [mem_union,or_assoc] using h

private theorem floor_exits (v : Price) (pos : Positive v) {b : ℝ} (mx : MaximalPotential v b)
    (F U R : Finset G) (ad : Admissible v (![F,U,R] : Stock))
    (p : potential v (![F,U,R] : Stock)=b) (ord : val (v 0) F<val (v 0) U) :
    (∃ s : Equiv.Perm Agent, EFX v (reorder (![F,U,R] : Stock) s) ∧ (s 0=0 ∨ s 0=1)) ∨
    TwoWith v U := by
  let T : Stock := ![F,U,R]
  by_cases matchP : MatchingPattern (fun i j=>Accepts v i T j)
  · left
    rcases matchP with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
    · exact ⟨Equiv.ofBijective ![0,1,2] (by decide),fair_reordered v T _
        (by intro i;fin_cases i <;> assumption),Or.inl rfl⟩
    · exact ⟨Equiv.ofBijective ![0,2,1] (by decide),fair_reordered v T _
        (by intro i;fin_cases i <;> assumption),Or.inl rfl⟩
    · exact ⟨Equiv.ofBijective ![1,0,2] (by decide),fair_reordered v T _
        (by intro i;fin_cases i <;> assumption),Or.inr rfl⟩
    · exact ⟨Equiv.ofBijective ![1,2,0] (by decide),fair_reordered v T _
        (by intro i;fin_cases i <;> assumption),Or.inr rfl⟩
  · right
    obtain ⟨_,_,_,cap⟩ := mx
    have bound (W : Stock) (a : Admissible v W) : potential v W ≤ potential v T := (cap W a).trans_eq p.symm
    obtain ⟨g,t,dg,dt⟩ := terminal_data v pos T ad ord bound matchP
    exact two_in_terminal_middle v pos T ad ord bound dg dt

theorem whole_price_charge (v : Price) (pos : Positive v) {b : ℝ}
    (mx : MaximalPotential v b) (X Y : Stock) (only : Catalogue v X Y)
    (F D E : Finset G) (seen : Seen X Y F) (c : Cut univ F D E)
    (up : b≤val (v 0) F) (high : b<val (v 0) D)
    (j : Agent) (nz : j≠0) (jf : Pays (v j) E F) (jd : Pays (v j) E D) :
    ∃ U : Finset G, U⊆D ∧ val (v 0) F<val (v 0) U ∧ Link X Y F U := by
  rcases lt_or_eq_of_le up with fHigh|eq
  · have a : Accepts v j (![F,D,E] : Stock) 2 := by
      intro i g m;fin_cases i
      · exact jf g m
      · exact jd g m
      · exact val_erase_le _ (fun x=>(pos j x).le) _ _ m
    have io : j=1 ∨ j=2 := by fin_cases j <;> simp_all
    rcases strict_potential_cap v pos mx F D E (full_cut c) j io a with no|no
    · exact (not_lt_of_ge no fHigh).elim
    · exact (not_lt_of_ge no high).elim
  · obtain ⟨U,R,sub,ad,pot,exp⟩ := trim_to_maximal_stock v pos mx F D E c eq.symm high j nz jf jd
    have ord := eq.symm.trans_lt exp
    refine ⟨U,sub,ord,?_⟩
    rcases floor_exits v pos mx F U R ad pot ord with ⟨s,fair,spec⟩|⟨P,Q,fp,ep,fq,eq',pu,qu,ne⟩
    · let W : Stock := reorder (![F,U,R] : Stock) s
      have wf : W (s.symm 0)=F := by simp [W,reorder]
      have wu : W (s.symm 1)=U := by simp [W,reorder]
      refine ⟨W,only W (full_reorder _ ad.1 s) fair,⟨_,wf⟩,⟨_,wu⟩,?_⟩
      rcases spec with e|e
      · left; simp [W,reorder,e]
      · right; simp [W,reorder,e]
    · have hP := only P fp ep
      have hQ := only Q fq eq'
      have both : X 0=U ∧ Y 0=U := by
        rcases hP with px|py <;> rcases hQ with qx|qy
        · exact (ne (px.trans qx.symm)).elim
        · exact ⟨px ▸ pu,qy ▸ qu⟩
        · exact ⟨qx ▸ qu,py ▸ pu⟩
        · exact (ne (py.trans qy.symm)).elim
      obtain ⟨Z,hz,fd⟩ := seen
      have zu : Z 0=U := hz.elim (fun h=>h ▸ both.1) (fun h=>h ▸ both.2)
      exact ⟨Z,hz,fd,⟨0,zu⟩,Or.inr zu⟩

private theorem charge_shift {F D E : Finset G} (c : Cut univ F D E)
    {g : G} (mg : g ∈ D) : Cut univ F (D.erase g) (insert g E) := by
  refine ⟨c.fd.mono_right (erase_subset g D), ?_, ?_, ?_⟩
  · apply disjoint_left.mpr
    intro y yf yi
    rcases mem_insert.mp yi with eq|ye
    · subst y;exact disjoint_left.mp c.fd yf mg
    · exact disjoint_left.mp c.fe yf ye
  · apply disjoint_left.mpr
    intro y yd yi
    rcases mem_insert.mp yi with eq|ye
    · exact (mem_erase.mp yd).1 eq
    · exact disjoint_left.mp c.de (mem_erase.mp yd).2 ye
  · rw [← c.full]
    ext y
    by_cases eq : y=g
    · subst y;simp [mg]
    · simp [eq]

theorem deletion_charge (v : Price) (pos : Positive v) {b : ℝ} (mx : MaximalPotential v b)
    (X Y : Stock) (only : Catalogue v X Y) (F D E : Finset G)
    (seen : Seen X Y F) (c : Cut univ F D E) (up : b≤val (v 0) F)
    (j : Agent) (nz : j≠0) (jf : Pays (v j) E F) (jd : Pays (v j) E D)
    (g : G) (hg : g∈D) (failed : val (v 0) F<val (v 0) (D.erase g)) :
    ∃ U : Finset G, U⊆D.erase g ∧ val (v 0) F<val (v 0) U ∧ Link X Y F U := by
  have rise : val (v j) E≤val (v j) (insert g E) := val_mono _ (fun x=>(pos j x).le) (subset_insert g E)
  apply whole_price_charge v pos mx X Y only F (D.erase g) (insert g E) seen
    (charge_shift c hg) up (up.trans_lt failed) j nz
  · exact fun x hx => (jf x hx).trans rise
  · intro x hx
    exact (val_mono _ (fun y=>(pos j y).le) (erase_subset_erase x (erase_subset g D))).trans
      ((jd x (mem_erase.mp hx).2).trans rise)

theorem paid_unless_compatible (v : Price) (pos : Positive v) {b : ℝ} (mx : MaximalPotential v b)
    (X Y : Stock) (only : Catalogue v X Y) (F D E : Finset G)
    (seen : Seen X Y F) (c : Cut univ F D E) (up : b≤val (v 0) F)
    (j : Agent) (nz : j≠0) (jf : Pays (v j) E F) (jd : Pays (v j) E D)
    (small : ∀ U, U⊂D → Link X Y F U → val (v 0) U≤val (v 0) F) : Pays (v 0) F D := by
  intro g hg
  by_contra! no
  obtain ⟨U,ud,rich,lk⟩ := deletion_charge v pos mx X Y only F D E seen c up j nz jf jd g hg no
  exact (not_lt_of_ge (small U (ssubset_iff_exists_subset_erase.mpr ⟨g,hg,ud⟩) lk)) rich

end AllocationTheory.BareSpecial.Cuts

namespace AllocationTheory.BareSpecial.Cuts
open AllocationTheory.AllInventory AllocationTheory.BareSpecial Finset
open Finset
open AllocationTheory.CrossingScalar (Pays)
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => Agent → G → ℝ
local notation "Stock" => Agent → Finset G

theorem fresh_own_head_bound (v : Price) (pos : Positive v) {b : ℝ} (mx : MaximalPotential v b)
    (X Y : Stock) (only : Catalogue v X Y) (Z : Stock) (fz : Full Z) (ez : EFX v Z)
    (g : G) (nx : (Z 0).erase g≠X 0) (ny : (Z 0).erase g≠Y 0)
    (n1 : (Z 1).Nonempty) (n2 : (Z 2).Nonempty) : val (v 0) ((Z 0).erase g)≤b := by
  have shrink (i : Agent) : Pays (v i) (Z i) ((Z 0).erase g) := by
    intro h prop
    exact (val_mono _ (fun t=>(pos i t).le) (erase_subset_erase h (erase_subset g _))).trans
      (ez i 0 h (mem_erase.mp prop).2)
  exact partial_target_bound v pos mx X Y only _ _ _ nx ny
    ((full_disjoint Z fz (by decide : (1:Agent)≠0)).mono_right (erase_subset g _))
    ((full_disjoint Z fz (by decide : (2:Agent)≠0)).mono_right (erase_subset g _))
    (full_disjoint Z fz (by decide)) n1 n2 (shrink 1) (shrink 2) (ez 1 2) (ez 2 1)

theorem ordinary_cap (v : Price) (pos : Positive v) {b : ℝ} (mx : MaximalPotential v b)
    (D E F : Finset G) (full : Full (![D,E,F] : Stock)) (j : Agent) (nz : j≠0)
    (jd : Pays (v j) F D) (je : Pays (v j) F E) : val (v 0) D≤b ∨ val (v 0) E≤b := by
  have io : j=1 ∨ j=2 := by fin_cases j <;> simp_all
  apply strict_potential_cap v pos mx D E F full j io
  intro i g hg;fin_cases i
  · exact jd g hg
  · exact je g hg
  · exact val_erase_le _ (fun t=>(pos j t).le) _ _ hg

theorem foreign_head_bound (v : Price) (pos : Positive v) {b : ℝ} (mx : MaximalPotential v b)
    (Z : Stock) (fz : Full Z) (ez : EFX v Z) (j : Agent) (nz : j≠0) (g : G) (hg : g∈Z j) :
    val (v 0) ((Z j).erase g)≤b := by
  have hg1 := ez 0 j g hg
  have hg2 := val_erase_le (v 0) (fun t=>(pos 0 t).le) g (Z j) hg
  fin_cases j
  · contradiction
  · have eq : (![Z 0,Z 1,Z 2] : Stock)=Z := by funext i; fin_cases i <;> rfl
    rcases ordinary_cap v pos mx (Z 0) (Z 1) (Z 2) (eq ▸ fz) 2 (by decide) (ez 2 0) (ez 2 1) with a|a
    · exact hg1.trans a
    · exact hg2.trans a
  · let p : Equiv.Perm Agent := Equiv.ofBijective ![0,2,1] (by decide)
    have eq : (![Z 0,Z 2,Z 1] : Stock)=reorder Z p := by funext i;fin_cases i <;> rfl
    rcases ordinary_cap v pos mx (Z 0) (Z 2) (Z 1) (eq ▸ full_reorder Z fz p)
      1 (by decide) (ez 1 0) (ez 1 2) with a|a
    · exact hg1.trans a
    · exact hg2.trans a

end AllocationTheory.BareSpecial.Cuts

namespace AllocationTheory.BareSpecial.Cuts
open AllocationTheory.AllInventory AllocationTheory.BareSpecial Finset
open Finset
open AllocationTheory.CrossingScalar (Pays)
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => Agent → G → ℝ
local notation "Stock" => Agent → Finset G

theorem high_cut_fair (v : Price) (pos : Positive v) {b : ℝ} (mx : MaximalPotential v b)
    (F P Q : Finset G) (f : Full (![F,P,Q] : Stock)) (high : b<val (v 0) F)
    (pf : Pays (v 1) P F) (pq : Pays (v 1) P Q) (qf : Pays (v 2) Q F) (qp : Pays (v 2) Q P) :
    EFX v (![F,P,Q] : Stock) := by
  have p := (ordinary_cap v pos mx F P Q f 2 (by decide) qf qp).resolve_left high.not_ge
  let pi : Equiv.Perm Agent := Equiv.ofBijective ![0,2,1] (by decide)
  have swap : (![F,Q,P] : Stock)=reorder (![F,P,Q] : Stock) pi := by funext i;fin_cases i <;>rfl
  have q := (ordinary_cap v pos mx F Q P (swap ▸ full_reorder _ f pi) 1 (by decide) pf pq).resolve_left high.not_ge
  intro i j g hg
  fin_cases i <;> fin_cases j
  · exact val_erase_le _ (fun g=>(pos 0 g).le) _ _ hg
  · exact (val_erase_le _ (fun g=>(pos 0 g).le) _ _ hg).trans (p.trans high.le)
  · exact (val_erase_le _ (fun g=>(pos 0 g).le) _ _ hg).trans (q.trans high.le)
  · exact pf g hg
  · exact val_erase_le _ (fun g=>(pos 1 g).le) _ _ hg
  · exact pq g hg
  · exact qf g hg
  · exact qp g hg
  · exact val_erase_le _ (fun g=>(pos 2 g).le) _ _ hg

def Raw (w : G→ℝ) (S F A : Finset G) : Prop :=
  A⊆S ∧ A.Nonempty ∧ (S\A).Nonempty ∧ Pays w A F ∧ Pays w (S\A) F

private theorem cc {S U : Finset G} (us : U⊆S) : S\(S\U)=U := by
  ext g;simp only [mem_sdiff];constructor
  · rintro ⟨ss,m⟩;by_contra no;exact m ⟨ss,no⟩
  · intro h;exact ⟨us h,fun no=>no.2 h⟩

structure Split (w : G→ℝ) (S F U : Finset G) : Prop where
  sub : U⊆S
  nh : U.Nonempty
  nt : (S\U).Nonempty
  head : Pays w U F
  tail : Pays w (S\U) F
  ht : Pays w U (S\U)
  th : Pays w (S\U) U

theorem Split.flip {w : G→ℝ} {S F U : Finset G} (s : Split w S F U) : Split w S F (S\U) := by
  constructor
  · exact sdiff_subset
  all_goals try rw [cc s.sub]
  all_goals first | exact s.nt | exact s.nh | exact s.tail | exact s.head | exact s.th | exact s.ht

private theorem choosing (w h : G→ℝ) (nw : ∀ g,0≤w g) (nh : ∀ g,0≤h g)
    (S F A : Finset G) (raw : Raw w S F A)
    (adequate : ∀ g∈F, ∀ U⊆S, val h (F.erase g)≤max (val h U) (val h (S\U))) :
    ∃ U,Split w S F U ∧ Pays h (S\U) F ∧ Pays h (S\U) U := by
  obtain ⟨us,an,at',ha,hb⟩ := raw
  obtain ⟨U,uu,un,ut,up,uq,ht,th⟩ := TwoRow.balance w nw S A us an at'
  have s : Split w S F U := ⟨uu,un,ut,fun g m=>(le_min (ha g m) (hb g m)).trans up,
    fun g m=>(le_min (ha g m) (hb g m)).trans uq,ht,th⟩
  rcases le_total (val h U) (val h (S\U)) with e|e
  · exact ⟨U,s,fun g m=>by change val h _≤val h _;simpa [max_eq_right e] using adequate g m U uu,
      fun g m=>(val_erase_le h nh _ _ m).trans e⟩
  · refine ⟨S\U,s.flip,?_,?_⟩ <;> rw [cc uu]
    · exact fun g m=> by change val h _≤val h _;simpa [max_eq_left e] using adequate g m U uu
    · exact fun g m=>(val_erase_le h nh _ _ m).trans e

private theorem mean_of_raw (w : G→ℝ) (nn : ∀ g,0≤w g) {S F A : Finset G}
    (raw : Raw w S F A) (g : G) (gF : g∈F) :
    ∀ U⊆S,val w (F.erase g)≤max (val w U) (val w (S\U)) := by
  have eq : val w (S\A) + val w A = val w S := sum_sdiff raw.1
  have a : val w (F.erase g) ≤ val w A := raw.2.2.2.1 g gF
  have b : val w (F.erase g) ≤ val w (S\A) := raw.2.2.2.2 g gF
  apply TwoRow.chooser_floor w nn _ _ (Or.inr ?_)
  change 2*val w (F.erase g)≤val w S
  linarith

private theorem complement_full (F U : Finset G) (sub : U⊆univ\F) :
    Full (![F,U,(univ\F)\U] : Stock) := by
  apply full_three _ _ _
  · exact disjoint_left.mpr (fun _ f u=>(mem_sdiff.mp (sub u)).2 f)
  · exact disjoint_left.mpr (fun _ f u=>(mem_sdiff.mp (mem_sdiff.mp u).1).2 f)
  · exact disjoint_left.mpr (fun _ u h=>(mem_sdiff.mp h).2 u)
  · intro g;by_cases f : g∈F
    · exact Or.inl f
    · by_cases u : g∈U <;> simp [u,f]

theorem dual_divider (v : Price) (pos : Positive v) {b : ℝ} (mx : MaximalPotential v b)
    (F A B : Finset G) (above : b<val (v 0) F)
    (a : Raw (v 1) (univ\F) F A) (d : Raw (v 2) (univ\F) F B) : TwoWith v F := by
  let S : Finset G := univ\F
  obtain ⟨U,u,p2,h2⟩ := choosing (v 1) (v 2) (fun g=>(pos 1 g).le) (fun g=>(pos 2 g).le)
    S F A a (mean_of_raw (v 2) (fun g=>(pos 2 g).le) d)
  obtain ⟨V,q,p1,h1⟩ := choosing (v 2) (v 1) (fun g=>(pos 2 g).le) (fun g=>(pos 1 g).le)
    S F B d (mean_of_raw (v 1) (fun g=>(pos 1 g).le) a)
  have fu : Full (![F,U,S\U] : Stock) := complement_full F U u.sub
  have fv : Full (![F,S\V,V] : Stock) := by
    have f : Full (![F,S\V,S\(S\V)] : Stock) := complement_full F (S\V) sdiff_subset
    simpa only [cc q.sub] using f
  have eu := high_cut_fair v pos mx _ _ _ fu above u.head u.ht p2 h2
  have ev := high_cut_fair v pos mx _ _ _ fv above p1 h1 q.head q.ht
  by_cases eq : U=S\V
  · have eq2 : S\U=V := by rw [eq,cc q.sub]
    have ft : Full (![F,S\U,U] : Stock) := by
      have f : Full (![F,S\U,S\(S\U)] : Stock) := complement_full F (S\U) sdiff_subset
      simpa only [cc u.sub] using f
    have qe : V=S\U := eq2.symm
    have bU : Pays (v 2) U F := eq ▸ q.tail
    have bVU : Pays (v 2) U (S\U) := by simpa only [eq,cc q.sub] using q.th
    refine ⟨_,_,fu,eu,ft,high_cut_fair v pos mx _ _ _ ft above u.tail u.th bU bVU,rfl,rfl,?_⟩
    intro same;have e : U=S\U := congrFun same 1
    obtain ⟨g,mg⟩ := u.nh
    exact (mem_sdiff.mp (e ▸ mg)).2 mg
  · exact ⟨_,_,fu,eu,fv,ev,rfl,rfl,fun no=>eq (congrFun no 1)⟩

theorem scalar_s (v : Price) (pos : Positive v) {b : ℝ} (mx : MaximalPotential v b)
    (X Y : Stock) (only : Catalogue v X Y) (F A B : Finset G)
    (fresh : X 0≠F ∨ Y 0≠F) (a : Raw (v 1) (univ\F) F A) (d : Raw (v 2) (univ\F) F B) :
    val (v 0) F≤b := by
  by_contra! h
  obtain ⟨P,Q,fp,ep,fq,eq,pu,qu,ne⟩ := dual_divider v pos mx F A B h a d
  rcases only _ fp ep with rfl|rfl <;> rcases only _ fq eq with rfl|rfl
  · exact ne rfl
  · exact fresh.elim (fun n=>n pu) (fun n=>n qu)
  · exact fresh.elim (fun n=>n qu) (fun n=>n pu)
  · exact ne rfl

end AllocationTheory.BareSpecial.Cuts
