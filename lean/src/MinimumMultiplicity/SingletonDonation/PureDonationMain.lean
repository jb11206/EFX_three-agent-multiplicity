import MinimumMultiplicity.SingletonDonation.PureDonationRecuts

namespace AllocationTheory.Singletons
open Finset ValuationTools.FiniteRepricing
open AllocationTheory.AllInventory (Agent val Accepts reorder)
variable {n : Nat}
local notation "A" => Agent
local notation "G" => Fin (n+4)
local notation "Market" => (A→G→ℝ)
local notation "Owner" => (G→A)
local notation "Pk" => (A→Finset G)
set_option maxHeartbeats 0

def BareSingletonCutLaw : Prop :=
  ∀ (k : Nat) (v : A→Fin (k+4)→ℝ), AllInventory.Positive v →
    ∀ {b : ℝ}, BareSpecial.MaximalPotential v b →
    (∀ T,¬BareSpecial.TwoWith v T) →
    ∀ (H U V : Finset (Fin (k+4))),
      AllInventory.Full (![H,U,V] : A→Finset (Fin (k+4))) →
      b≤val (v 0) H → Accepts v 1 ![H,U,V] 1 → Accepts v 2 ![H,U,V] 2 →
      ∀ (listed : Finset (Fin (k+4))→Prop),
        (∀ Q : A→Finset (Fin (k+4)), AllInventory.Full Q → AllInventory.EFX v Q →
          (∃ i : A,Q i=H) → ∀ i,listed (Q i)) →
        (∀ T, listed T → b<val (v 0) T → ¬T⊂U) →
        (∀ T, listed T → b<val (v 0) T → ¬T⊂V) →
        AllInventory.EFX v ![H,U,V]

namespace PureGift
variable {v : A → Fin (n+4) → ℝ} {p : @Pair n v} {g h : Fin (n+4)} (I : @PureGift n v p g h)
include I
local notation "Z" => R p
local notation "B" => K p
local notation "V" => D p g
local notation "F" => H h

theorem no_reciprocal (a : Accepts v 0 (packet p.Y) 2)
    (c : Accepts v 2 (packet p.Y) 0) : False := by
  let r : Equiv.Perm A := Equiv.swap 0 2
  have good (j : A) : Accepts v j (packet p.Y) (r j) := by
    fin_cases j
    · exact a
    · exact p.exhaustive.fairY 1
    · exact c
  have fair := AllInventory.fair_reordered v _ r good
  have full := AllInventory.full_reorder _ p.exhaustive.fullY r
  rcases p.only_packets _ full fair with old|new
  · have eq : packet p.Y 0=F := (congrFun old 2).trans I.house
    have sz := I.nonbare_new 0
    rw [eq,card_singleton] at sz
    omega
  · have inj := AllInventory.receipt_injective v p.positive _
      p.exhaustive.fullY p.exhaustive.fairY (show packet p.Y 2=packet p.Y 0 from congrFun new 0)
    exact (by decide : (2:A)≠0) inj

theorem low_quote (cheap : val (v 2) B≤v 2 h) :
    ∃ b, BareSpecial.MaximalPotential (AllInventory.rowPrice (Equiv.swap 0 2) v) b ∧ b≤v 2 h := by
  obtain ⟨b,mb,houseRoute⟩:=p.exhaustive.attaining_at_row p.positive p.generic 2 I.houseMoves
  rcases houseRoute with old|new
  · obtain ⟨t,t2,paid,quote⟩:=old
    have hb : b≤val (v 2) (packet p.X 2) := quote ▸ min_le_left _ _
    exact ⟨b,mb,by simpa [I.house,AllInventory.val] using hb⟩
  have flexA := I.quoteA
  have rigidB : Rigid v (packet p.Y) 1 := by
    intro t t1 paid
    obtain ⟨j,rig⟩ := rigid_on_old p.flip (flip_diff p I.diff)
    change Rigid v (packet p.Y) j at rig
    fin_cases j
    · obtain ⟨_,_,u,nu,pay,_⟩:=flexA
      exact rig u nu pay
    · exact rig t t1 paid
    · obtain ⟨u,nu,pay,_⟩:=new
      exact rig u nu pay
  obtain ⟨s,sm,headS,hS⟩:=I.maxB B I.bankWide
  obtain ⟨t,tm,headT,hT⟩:=I.maxB Z I.donorWide
  obtain ⟨q,qm,_,higher⟩:=rigid_peak I.nn (packet p.Y) 1 rigidB
  have aboveK : v 1 h≤val (v 1) ((B).erase s) := by
    have hk : v 1 h≤val (v 1) (packet p.Y 2) := by
      exact AllInventory.val_mono (v 1) (I.nn 1)
        (show ({h}:Finset G)⊆packet p.Y 2 by rw [I.housenew];exact subset_insert _ _)
        |> fun z=>by simpa [AllInventory.val] using z
    have qm' : q∈B := I.banknew ▸ qm
    have above := hk.trans (higher 2 (by decide)).le
    have paid : v 1 h≤val (v 1) ((B).erase q) := by simpa only [I.banknew] using above
    exact paid.trans (headS q qm')
  by_cases hs : val (v 1) ((Z).erase t)≤val (v 1) ((B).erase s)
  · exact (I.give_bank sm headS aboveK (fun r rm=>(headT r rm).trans hs)).elim
  have hk : val (v 1) ((B).erase s)≤val (v 1) ((Z).erase t) := le_of_lt (lt_of_not_ge hs)
  have payH := aboveK.trans hk
  have payK : GiftPays (v 1) ((Z).erase t) B := fun z zm=>(headS z zm).trans hk
  by_cases can : Accepts v 0 (packet p.Y) 1
  · exact (I.acceptBank tm can payH hT payK).elim
  obtain ⟨_,_,a,az,paidA,_⟩:=flexA
  have takesHouse : Accepts v 0 (packet p.Y) 2 := by
    fin_cases a
    · exact (az rfl).elim
    · exact (can paidA).elim
    · exact paidA
  obtain ⟨c,cz,paidC,quoteC⟩:=new
  fin_cases c
  · exact (I.no_reciprocal takesHouse paidC).elim
  · have hc : b≤val (v 2) (packet p.Y 1) := quoteC ▸ min_le_right _ _
    exact ⟨b,mb,(show b≤val (v 2) B from I.banknew ▸ hc).trans cheap⟩
  · exact (cz rfl).elim

private theorem pool_cover (S U W : Finset G) (eq : U∪W=S)
    (dis : Disjoint U W) (A0 : Finset G) (old : AllInventory.Full (![A0,B,Z]:Pk))
    (pool : S=B∪Z) :
    AllInventory.Full (![A0,U,W]:Pk) := by
  have du : Disjoint A0 U := disjoint_left.mpr fun t ta tu => by
    have tt : t∈B∪Z := pool ▸ eq ▸ mem_union_left W tu
    rcases mem_union.mp tt with hb|hz
    · exact disjoint_left.mp (AllInventory.full_disjoint _ old (i:=0) (j:=1) (by decide)) ta hb
    · exact disjoint_left.mp (AllInventory.full_disjoint _ old (i:=0) (j:=2) (by decide)) ta hz
  have dw : Disjoint A0 W := disjoint_left.mpr fun t ta tw => by
    have tt : t∈B∪Z := pool ▸ eq ▸ mem_union_right U tw
    rcases mem_union.mp tt with hb|hz
    · exact disjoint_left.mp (AllInventory.full_disjoint _ old (i:=0) (j:=1) (by decide)) ta hb
    · exact disjoint_left.mp (AllInventory.full_disjoint _ old (i:=0) (j:=2) (by decide)) ta hz
  refine AllInventory.full_three A0 U W du dw dis ?_
  intro t
  rcases AllInventory.full_cover _ old t with h|h|h
  · exact Or.inl h
  · exact Or.inr (mem_union.mp (eq.symm ▸ pool.symm ▸ mem_union_left _ h))
  · exact Or.inr (mem_union.mp (eq.symm ▸ pool.symm ▸ mem_union_right _ h))

theorem scalar_split :
    ∃ P Q : Finset G, Disjoint P Q ∧ P∪Q=B∪Z ∧
      GiftPays (v 1) P Q ∧ GiftPays (v 0) Q P ∧ ¬Z⊆P ∧ ¬Z⊆Q := by
  let S := B∪Z
  have dis : Disjoint B Z := AllInventory.full_disjoint _ p.exhaustive.fullX
    (i:=1) (j:=0) (by decide)
  have nZ : (Z).Nonempty := card_pos.mp (by have := I.donorWide;omega)
  have nS : (S \ Z).Nonempty := by
    obtain ⟨t,tm⟩:=card_pos.mp ((by decide : 0<2).trans_le I.bankWide)
    exact ⟨t,mem_sdiff.mpr ⟨mem_union_left _ tm,fun z=>disjoint_left.mp dis tm z⟩⟩
  obtain ⟨U,us,un,wn,_,_,uv,vu⟩ := TwoRow.balance (v 0) (I.nn 0)
    S Z (fun _ t=>mem_union_right B t) nZ nS
  let W := S \ U
  have uw : U∪W=S := union_sdiff_of_subset us
  have disUW : Disjoint U W := disjoint_left.mpr fun t tu tw=>(mem_sdiff.mp tw).2 tu
  have high : val (v 0) B<val (v 0) ((Z).erase g) := I.literal_peak.2 1 (by decide)
  have noKeep (P Q : Finset G) (cover : P∪Q=S) (pair : Disjoint P Q)
      (fa : GiftPays (v 0) P Q) : ¬Z⊆Q := by
    intro zq
    have pb : P⊆B := by
      intro t tp
      have total : t∈B∪Z := by
        change t∈S
        rw [←cover]
        exact mem_union_left _ tp
      exact (mem_union.mp total).resolve_right (fun tz=>disjoint_left.mp pair tp (zq tz))
    have fee := (AllInventory.head_mono (v 0) (I.nn 0) zq g).trans (fa g (zq I.donorMem))
    exact (not_lt_of_ge (fee.trans (AllInventory.val_mono (v 0) (I.nn 0) pb))) high
  have notW := noKeep U W uw disUW uv
  have notU := noKeep W U ((union_comm _ _).trans uw) disUW.symm vu
  rcases le_total (val (v 1) W) (val (v 1) U) with buy|buy
  · exact ⟨U,W,disUW,uw,gift_sink _ (I.nn 1) buy,vu,notU,notW⟩
  · exact ⟨W,U,disUW.symm,(union_comm _ _).trans uw,gift_sink _ (I.nn 1) buy,uv,notW,notU⟩

theorem low_bank (bankLaw : BareSingletonCutLaw) (cheap : val (v 2) B≤v 2 h) : False := by
  obtain ⟨b,mb,house⟩:=I.low_quote cheap
  let sw : Equiv.Perm A := Equiv.swap 0 2
  let w := AllInventory.rowPrice sw v
  let old := p.exhaustive.relabel sw
  have Xold : reorder (packet p.X) sw=(![F,B,Z]:Pk) := by
    rw [I.oldForm];funext i;fin_cases i <;> rfl
  have fX : AllInventory.Full (![F,B,Z] : Pk) := Xold ▸ old.fullX
  have move : reorder (packet p.X) sw 0 ≠ reorder (packet p.Y) sw 0 := I.houseMoves
  obtain ⟨U,W,dis,cover,buy1,buy2,nU,nW⟩:=I.scalar_split
  have full : AllInventory.Full (![F,U,W]:Pk) :=
    I.pool_cover (B∪Z) U W cover dis F fX rfl
  have nn : Nonnegative w := fun i g=>(p.positive (sw i) g).le
  have guard1 : Accepts w 1 ![F,U,W] 1 :=
    self1 nn (gift_singleton _ (nn 1) U h) buy1
  have guard2 : Accepts w 2 ![F,U,W] 2 :=
    self2 nn (gift_singleton _ (nn 2) W h) buy2
  let listed : Finset G→Prop := fun T=>T=F ∨ T=B ∨ T=Z
  have catalogue (P : Pk) (pf : AllInventory.Full P) (ok : AllInventory.EFX w P)
      (displays : ∃ i:A,P i=F) (i:A) : listed (P i) := by
    rcases old.exhaust P pf ok with e|e
    · rw [e,Xold]
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · obtain ⟨j,jm⟩:=displays
      have wj:=I.nonbare_new (sw j)
      change 2≤(reorder (packet p.Y) sw j).card at wj
      rw [←e,jm,card_singleton] at wj
      omega
  have cheapF : b≤val (w 0) F := by simpa [w,sw,H,AllInventory.rowPrice,AllInventory.val] using house
  have cheapB : val (w 0) B≤val (w 0) F := by
    simpa [w,sw,H,AllInventory.rowPrice,AllInventory.val] using cheap
  have avoid (exactH : b=val (w 0) F) (Q : Finset G)
      (noH : h∉Q) (noZ : ¬Z⊆Q) (T : Finset G)
      (l : listed T) (exp : b<val (w 0) T) : ¬T⊂Q := by
    intro sub
    rcases l with rfl|rfl|rfl
    · exact noH (sub.le (mem_singleton_self _))
    · exact (not_lt_of_ge (cheapB.trans exactH.symm.le)) exp
    · exact noZ sub.le
  have noU : h∉U := fun hm=>disjoint_left.mp
    (AllInventory.full_disjoint _ full (i:=0) (j:=1) (by decide)) (mem_singleton_self _) hm
  have noW : h∉W := fun hm=>disjoint_left.mp
    (AllInventory.full_disjoint _ full (i:=0) (j:=2) (by decide)) (mem_singleton_self _) hm
  have fair : AllInventory.EFX w ![F,U,W] := by
    rcases eq_or_lt_of_le cheapF with exactH|strict
    · exact bankLaw n w (fun i z=>p.positive (sw i) z) mb (old.no_repeat_zero move) F U W
        full cheapF guard1 guard2 listed catalogue
        (avoid exactH U noU nU) (avoid exactH W noW nW)
    · exact gift_strict_support w (fun i z=>p.positive (sw i) z) mb F U W full strict guard1 guard2
  rcases old.exhaust _ full fair with e|e
  · have eq : W=Z := (congrFun e 2).trans (congrFun Xold 2)
    exact nW (by rw [eq])
  · have w0:=I.nonbare_new 2
    have eq : F=packet p.Y 2 := congrFun e 0
    rw [←eq,card_singleton] at w0
    omega

theorem impossible (bankLaw : BareSingletonCutLaw) : False := by
  rcases le_total (val (v 2) B) (v 2 h) with low|high
  · exact I.low_bank bankLaw low
  · exact I.high_bank high

end PureGift
theorem weak_three_of_pure_donation_of_rule (rule : BareSingletonCutLaw)
    {m : Nat} (hm : 3≤m) (v : A→Fin m→ℝ) (nn : Nonnegative v)
    {X Y : Fin m→A} (ne : X≠Y) (fx : Fair v X) (fy : Fair v Y)
    {g h : Fin m} (bare : packet X 2={h}) (donor : g∈packet X 0)
    (next : Y=fun t=>if t=g then 2 else X t)
    (donorAfter : 2≤((packet X 0).erase g).card)
    (bankWide : 2≤(packet X 1).card) : 3≤count v := by
  by_cases eq : m=3
  · subst m;exact three_at_three v nn
  obtain ⟨k,rfl⟩ : ∃ k,m=k+4 := ⟨m-4,by omega⟩
  classical
  by_contra! capped
  obtain ⟨u,pos,gen,ord⟩ := pricing v nn
  have two := AllInventory.at_least_two_all_rungs (by omega : 3≤k+4) u (fun r t=>(pos r t).le)
  have eq : fairMaps u=fairMaps v := eq_of_subset_of_card_le (inclusion v u ord)
    (show (fairMaps v).card≤(fairMaps u).card from (by omega : count v≤count u))
  have memEquiv (w : A→Fin (k+4)→ℝ) (T : Fin (k+4)→A) : T∈fairMaps w↔Fair w T := by simp [fairMaps]
  have ux : Fair u X := (memEquiv u X).mp (eq ▸ (memEquiv v X).mpr fx)
  have uy : Fair u Y := (memEquiv u Y).mp (eq ▸ (memEquiv v Y).mpr fy)
  have only : ∀ T,Fair u T→T=X ∨ T=Y := fun T fair =>
    only_of_small ne fx fy capped T ((memEquiv v T).mp (eq.symm ▸ (memEquiv u T).mpr fair))
  let p : Pair u := ⟨X,Y,ne,pos,gen,ux,uy,only⟩
  let I : PureGift p g h := ⟨bare,donor,next,donorAfter,bankWide⟩
  exact I.impossible rule

end AllocationTheory.Singletons
