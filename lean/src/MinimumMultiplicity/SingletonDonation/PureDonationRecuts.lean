import MinimumMultiplicity.SingletonDonation.PureDonationCore

namespace AllocationTheory.Singletons
open Finset ValuationTools.FiniteRepricing
open AllocationTheory.AllInventory (Agent val Accepts reorder)
variable {n : Nat}
local notation "A" => Agent
local notation "G" => Fin (n+4)
local notation "Market" => (A→G→ℝ)
local notation "Pk" => (A→Finset G)
set_option maxHeartbeats 0

def GiftPays (w : G→ℝ) (P Q : Finset G) := ∀ t∈Q,val w (Q.erase t)≤val w P

theorem gift_own (w : G→ℝ) (nn : ∀ t,0≤w t) (P : Finset G) : GiftPays w P P :=
  fun t tt=>AllInventory.val_erase_le w nn t P tt

theorem gift_sink (w : G→ℝ) (nn : ∀ t,0≤w t) {P Q : Finset G}
    (l : val w Q≤val w P) : GiftPays w P Q :=
  fun t tt=>(AllInventory.val_erase_le w nn t Q tt).trans l

theorem gift_smaller (w : G→ℝ) (nn : ∀ t,0≤w t) {P Q T : Finset G}
    (sub : T⊆Q) (paid : GiftPays w P Q) : GiftPays w P T :=
  fun x xx=>(AllInventory.head_mono w nn sub x).trans (paid x (sub xx))

theorem gift_grows (w : G→ℝ) (nn : ∀ t,0≤w t) {P Q T : Finset G}
    (sub : P⊆T) (paid : GiftPays w P Q) : GiftPays w T Q :=
  fun x xx=>(paid x xx).trans (AllInventory.val_mono _ nn sub)

theorem gift_singleton (w : G→ℝ) (nn : ∀ t,0≤w t) (P : Finset G) (h : G) : GiftPays w P {h} := by
  intro t tt
  obtain rfl:=mem_singleton.mp tt
  simpa [AllInventory.val] using AllInventory.val_nonneg w nn P

theorem gift_pair (w : G→ℝ) {P : Finset G} {h t : G} (th : t≠h)
    (hh : w h≤val w P) (ht : w t≤val w P) : GiftPays w P (insert t {h}) := by
  intro s ss
  rcases mem_insert.mp ss with rfl|hs
  · simpa [th,AllInventory.val] using hh
  · obtain rfl:=mem_singleton.mp hs
    simpa [th,Ne.symm th,AllInventory.val] using ht

theorem gift_atom (w : G→ℝ) (nn : ∀ t,0≤w t) {P Q : Finset G} {g : G}
    (wide : 2≤Q.card) (gm : g∈Q) (p : GiftPays w P Q) : w g≤val w P := by
  have another : ∃ t∈Q,t≠g := by
    by_contra! no
    have le := card_le_card (show Q⊆{g} from fun t tt=>mem_singleton.mpr (no t tt))
    rw [card_singleton] at le
    omega
  obtain ⟨t,tm,tg⟩:=another
  have sub : ({g}:Finset G)⊆Q.erase t := singleton_subset_iff.mpr (mem_erase.mpr ⟨tg.symm,gm⟩)
  have pay := (AllInventory.val_mono w nn sub).trans (p t tm)
  simpa [AllInventory.val] using pay

theorem self0 {v : Market} {P Q R : Finset G} (nn : Nonnegative v)
    (q : GiftPays (v 0) P Q) (r : GiftPays (v 0) P R) : Accepts v 0 ![P,Q,R] 0 := by
  intro i t tt
  fin_cases i
  · exact gift_own _ (nn 0) P t tt
  · exact q t tt
  · exact r t tt

theorem self1 {v : Market} {P Q R : Finset G} (nn : Nonnegative v)
    (p : GiftPays (v 1) Q P) (r : GiftPays (v 1) Q R) : Accepts v 1 ![P,Q,R] 1 := by
  intro i t tt
  fin_cases i
  · exact p t tt
  · exact gift_own _ (nn 1) Q t tt
  · exact r t tt

theorem self2 {v : Market} {P Q R : Finset G} (nn : Nonnegative v)
    (p : GiftPays (v 2) R P) (q : GiftPays (v 2) R Q) : Accepts v 2 ![P,Q,R] 2 := by
  intro i t tt
  fin_cases i
  · exact p t tt
  · exact q t tt
  · exact gift_own _ (nn 2) R t tt

theorem gift_fair {v : Market} {W : Pk} (a : Accepts v 0 W 0)
    (b : Accepts v 1 W 1) (c : Accepts v 2 W 2) : AllInventory.EFX v W := by
  intro i
  fin_cases i
  · exact a
  · exact b
  · exact c

theorem gift_strict_support (v : Market) (hp : AllInventory.Positive v) {b : ℝ}
    (mx : BareSpecial.MaximalPotential v b) (P Q R : Finset G)
    (full : AllInventory.Full (![P,Q,R] : Pk)) (more : b<val (v 0) P)
    (aa : Accepts v 1 ![P,Q,R] 1) (bb : Accepts v 2 ![P,Q,R] 2) :
    AllInventory.EFX v ![P,Q,R] := by
  let sw : Equiv.Perm A := Equiv.swap 1 2
  have eq : reorder (![P,Q,R] : Pk) sw=(![P,R,Q]:Pk) := by
    funext j;fin_cases j <;> rfl
  have ff : AllInventory.Full (![P,R,Q] : Pk) := eq ▸ AllInventory.full_reorder _ full sw
  have asw : Accepts v 1 ![P,R,Q] 2 := by
    intro j t tt
    fin_cases j
    · exact aa 0 t tt
    · exact aa 2 t tt
    · exact aa 1 t tt
  have q₀ := (BareSpecial.strict_potential_cap v hp mx P Q R full 2 (Or.inr rfl) bb).resolve_left (not_le_of_gt more)
  have r₀ := (BareSpecial.strict_potential_cap v hp mx P R Q ff 1 (Or.inl rfl) asw).resolve_left (not_le_of_gt more)
  have nn : Nonnegative v := fun i g=>(hp i g).le
  exact gift_fair (self0 nn (gift_sink _ (nn 0) (q₀.trans more.le))
    (gift_sink _ (nn 0) (r₀.trans more.le))) aa bb

namespace PureGift
variable {v : A → Fin (n+4) → ℝ} {p : @Pair n v} {g h : Fin (n+4)} (I : @PureGift n v p g h)
include I
local notation "Z" => R p
local notation "B" => K p
local notation "V" => D p g
local notation "F" => H h

theorem donorWide : 2≤(Z).card := I.donorAfter.trans (card_le_card (erase_subset _ _))

theorem nn : Nonnegative v := fun i z=>(p.positive i z).le

theorem Xefx : AllInventory.EFX v ![Z,B,F] := I.oldForm ▸ p.exhaustive.fairX
theorem Yefx : AllInventory.EFX v ![V,B,hp h g] := I.newForm ▸ p.exhaustive.fairY

theorem fresh_paid {W : Pk} (full : AllInventory.Full W) (fair : AllInventory.EFX v W)
    (old : W≠packet p.X) (new : W≠packet p.Y) : False :=
  (p.only_packets W full fair).elim old new

theorem maxB (S : Finset G) (wide : 2≤S.card) :
    ∃ t∈S,(∀ x∈S,val (v 1) (S.erase x)≤val (v 1) (S.erase t)) ∧ v 1 t≤val (v 1) (S.erase t) := by
  have some : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨t,tt,best⟩:=exists_max_image S (fun x=>val (v 1) (S.erase x)) some
  have min (x:G) (xm:x∈S) : v 1 t≤v 1 x := by
    have one := AllInventory.val_erase (v 1) t S tt
    have two := AllInventory.val_erase (v 1) x S xm
    linarith [best x xm]
  have holds : 0<(S.erase t).card := by rw [card_erase_of_mem tt];omega
  obtain ⟨x,xm⟩:=card_pos.mp holds
  have sub : ({x}:Finset G)⊆S.erase t := singleton_subset_iff.mpr xm
  have pay := (min x (mem_of_mem_erase xm)).trans (show v 1 x≤val (v 1) (S.erase t) from
    by simpa [AllInventory.val] using AllInventory.val_mono _ (I.nn 1) sub)
  exact ⟨t,tt,best,pay⟩

theorem give_bank {t : G} (tm : t∈B)
    (best : ∀ x∈B,val (v 1) ((B).erase x)≤val (v 1) ((B).erase t))
    (pH : v 1 h≤val (v 1) ((B).erase t))
    (pZ : GiftPays (v 1) ((B).erase t) Z) : False := by
  have tB : p.X t=1 := (mem_filter.mp tm).2
  have safe := valid_gift_of_heads I.nn p.oldX (by decide : (1:A)≠2) I.house tB I.bankWide
    I.both_fund best pH (by
      intro j j1
      fin_cases j
      · exact pZ
      · exact (j1 rfl).elim
      · change GiftPays (v 1) ((B).erase t) (packet p.X 2)
        rw [I.house]; exact gift_singleton _ (I.nn 1) _ _)
  have tg := I.paid_gift_is_actual (by rw [tB];decide) safe
  exact (by decide : (0:A)≠1) (I.gOwner.symm.trans ((congrArg p.X tg).symm.trans tB))

theorem bank_for_house (hc : v 2 h≤val (v 2) B)
    (ah : GiftPays (v 1) F Z) (bh : GiftPays (v 1) F B) : False := by
  let r : Equiv.Perm A := Equiv.swap 1 2
  have eq : reorder (packet p.X) r=(![Z,F,B]:Pk) := by
    rw [I.oldForm];funext i;fin_cases i <;> rfl
  have full : AllInventory.Full (![Z,F,B]:Pk) :=
    eq ▸ AllInventory.full_reorder _ p.exhaustive.fullX r
  have fair := gift_fair
    (self0 I.nn (gift_singleton _ (I.nn 0) _ _) (I.Xefx 0 1))
    (self1 I.nn ah bh)
    (self2 I.nn (fun t tt=> (I.Xefx 2 0 t tt).trans (by simpa [AllInventory.val] using hc))
      (gift_singleton _ (I.nn 2) _ _))
  apply I.fresh_paid full fair
  · intro same
    have hB : B=F := (congrFun same 2).trans I.house
    have w := I.bankWide
    change 2≤(B).card at w
    rw [hB,card_singleton] at w
    omega
  · intro same
    have hB : F=B := (congrFun same 1).trans I.banknew
    have w := I.bankWide
    change 2≤(B).card at w
    rw [←hB,card_singleton] at w
    omega

theorem cut_after {t : G} (tm : t∈Z) :
    AllInventory.Full (![(Z).erase t,B,hp h t]:Pk) := by
  have own : p.X t=0 := (mem_filter.mp tm).2
  have nz : p.X t≠2 := by rw [own];decide
  let W := send p.X 2 t
  have eq : packet W=(![(Z).erase t,B,hp h t]:Pk) := by
    funext j;fin_cases j
    · change packet (send p.X 2 t) 0=(Z).erase t
      simpa only [own] using packet_send_from p.X 2 t nz
    · exact packet_send_unmoved p.X 2 t (by rw [own];decide) (by decide)
    · change packet (send p.X 2 t) 2=hp h t
      rw [packet_send_to p.X 2 t nz,I.house]
  exact eq ▸ packet_full W

theorem to_E_head {t : G} (tm : t∈Z) {P : Finset G}
    (old : GiftPays (v 0) P V) : GiftPays (v 0) P ((Z).erase t) := by
  by_cases tg:t=g
  · subst t;exact old
  intro y yy
  have ym := mem_of_mem_erase yy
  have yt := (mem_erase.mp yy).1
  by_cases yg:y=g
  · subst y
    have eq : ((Z).erase t).erase g = (V).erase t := by
      ext x
      simp only [mem_erase, D]
      tauto
    rw [eq]
    exact old t (mem_erase.mpr ⟨tg,tm⟩)
  let J := (((Z).erase t).erase g).erase y
  have left : ((Z).erase t).erase y = insert g J := by
    ext x;by_cases xg:x=g <;> simp [J,mem_erase,xg,I.donorMem,Ne.symm tg,Ne.symm yg]
  have right : (V).erase y = insert t J := by
    ext x;by_cases xt:x=t <;> simp [J,mem_erase,xt,tm,tg,Ne.symm yt,and_assoc,and_left_comm]
  have ng : g∉J := by simp [J]
  have nt : t∉J := by simp [J]
  have costs : val (v 0) (((Z).erase t).erase y) ≤ val (v 0) ((V).erase y) := by
    rw [left,right,AllInventory.val_insert _ _ _ ng,AllInventory.val_insert _ _ _ nt]
    exact add_le_add (I.gCheapest t tm) le_rfl
  exact costs.trans (old y (mem_erase.mpr ⟨yg,ym⟩))

theorem acceptBank {t : G} (tm : t∈Z) (can : Accepts v 0 (packet p.Y) 1)
    (buyH : v 1 h≤val (v 1) ((Z).erase t)) (buyT : v 1 t≤val (v 1) ((Z).erase t))
    (buyK : GiftPays (v 1) ((Z).erase t) B) : False := by
  let E := (Z).erase t
  let Gt := hp h t
  let perm : Equiv.Perm A := Equiv.swap 0 1
  have shapes : reorder (![E,B,Gt] : Pk) perm=(![B,E,Gt]:Pk) := by
    funext j;fin_cases j <;> rfl
  have full : AllInventory.Full (![B,E,Gt]:Pk) :=
    shapes ▸ AllInventory.full_reorder _ (I.cut_after tm) perm
  have grant : Accepts v 0 ![V,B,hp h g] 1 := I.newForm ▸ can
  have hh : v 0 h≤val (v 0) B := by
    simpa [hp,I.gh,AllInventory.val] using grant 2 g (by simp [hp])
  have gsingle : v 0 g≤val (v 0) B := by
    simpa [hp,I.gh,Ne.symm I.gh,AllInventory.val] using grant 2 h (by simp [hp])
  have ht : v 0 t≤val (v 0) B := by
    by_cases tg:t=g
    · simpa only [tg] using gsingle
    · exact gift_atom _ (I.nn 0) I.donorAfter (mem_erase.mpr ⟨tg,tm⟩) (grant 0)
  have fair := gift_fair
    (self0 I.nn (I.to_E_head tm (grant 0)) (gift_pair _ (I.donated_mem t tm) hh ht))
    (self1 I.nn buyK (gift_pair _ (I.donated_mem t tm) buyH buyT))
    (self2 I.nn (gift_grows _ (I.nn 2) (subset_insert _ _) (I.Xefx 2 1))
      (gift_grows _ (I.nn 2) (subset_insert _ _)
        (gift_smaller _ (I.nn 2) (erase_subset _ _) (I.Xefx 2 0))))
  have xBanks : B≠Z := fun e => (by decide : (1:A)≠0)
    (AllInventory.receipt_injective v p.positive _ p.exhaustive.fullX p.exhaustive.fairX e)
  have yBanks : B≠V := fun e => (by decide : (1:A)≠0)
    (AllInventory.receipt_injective v p.positive _ p.exhaustive.fullY p.exhaustive.fairY
      (I.banknew.trans (e.trans I.donornew.symm)))
  exact I.fresh_paid full fair
    (fun eq=>xBanks (congrFun eq 0))
    (fun eq=>yBanks ((congrFun eq 0).trans I.donornew))

theorem acceptHouse {t : G} (tm : t∈Z)
    (hc : v 2 h≤val (v 2) B)
    (buyH : v 1 h≤val (v 1) ((Z).erase t)) (buyT : v 1 t≤val (v 1) ((Z).erase t))
    (buyK : GiftPays (v 1) ((Z).erase t) B)
    {b : ℝ} (mx : BareSpecial.MaximalPotential (AllInventory.rowPrice (Equiv.swap 0 0) v) b)
    (bill : b≤val (v 0) (hp h g)) (can : Accepts v 0 (packet p.Y) 2) : False := by
  let E := (Z).erase t
  let Gt := hp h t
  let perm : Equiv.Perm A := Equiv.ofBijective ![2,0,1] (by decide)
  have shapes : reorder (![E,B,Gt] : Pk) perm=(![Gt,E,B]:Pk) := by
    funext j;fin_cases j <;> rfl
  have full : AllInventory.Full (![Gt,E,B]:Pk) :=
    shapes ▸ AllInventory.full_reorder _ (I.cut_after tm) perm
  have guard1 : Accepts v 1 ![Gt,E,B] 1 :=
    self1 I.nn (gift_pair _ (I.donated_mem t tm) buyH buyT) buyK
  have threshold : val (v 2) F≤val (v 2) B := by simpa [H,AllInventory.val] using hc
  have ht := (gift_atom _ (I.nn 2) I.donorWide tm (I.Xefx 2 0)).trans
    (show val (v 2) F≤val (v 2) B from threshold)
  have guard2 : Accepts v 2 ![Gt,E,B] 2 :=
    self2 I.nn (gift_pair _ (I.donated_mem t tm) hc ht)
      (fun q qm=>(gift_smaller _ (I.nn 2) (erase_subset t Z) (I.Xefx 2 0) q qm).trans threshold)
  have fair : AllInventory.EFX v ![Gt,E,B] := by
    by_cases tg:t=g
    · subst t
      have grant : Accepts v 0 ![V,B,hp h g] 2 := I.newForm ▸ can
      exact gift_fair (self0 I.nn (grant 0) (grant 1)) guard1 guard2
    have maxR : BareSpecial.MaximalPotential v b := by
      have eq : AllInventory.rowPrice (Equiv.swap 0 0) v=v := by
        funext i q; simp [AllInventory.rowPrice]
      exact eq ▸ mx
    have more : b<val (v 0) Gt := bill.trans_lt (by
      change val (v 0) (insert g {h})<val (v 0) (insert t {h})
      have ngh : g∉({h}:Finset G) := fun x=>I.gh (mem_singleton.mp x)
      have nth : t∉({h}:Finset G) := fun x=>I.donated_mem t tm (mem_singleton.mp x)
      rw [AllInventory.val_insert (v 0) g {h} ngh,
          AllInventory.val_insert (v 0) t {h} nth]
      exact add_lt_add_of_lt_of_le (I.gStrict t tm tg) le_rfl)
    exact gift_strict_support v p.positive maxR Gt E B full more guard1 guard2
  exact I.fresh_paid full fair
    (fun eq=>by
      have xeq : B=F := (congrFun eq 2).trans I.house
      have wb := I.bankWide
      change 2≤(B).card at wb
      rw [xeq,card_singleton] at wb
      omega)
    (fun eq=>(by decide : (1:A)≠2) (AllInventory.receipt_injective v p.positive _
      p.exhaustive.fullY p.exhaustive.fairY (I.banknew.trans (congrFun eq 2))))

theorem high_bank (hc : v 2 h≤val (v 2) B) : False := by
  obtain ⟨s,sm,headS,_⟩:=I.maxB B I.bankWide
  obtain ⟨t,tm,headT,atomT⟩:=I.maxB Z I.donorWide
  let k := val (v 1) ((B).erase s)
  let r := val (v 1) ((Z).erase t)
  by_cases bh : max k r≤v 1 h
  · have hh : v 1 h=val (v 1) F := by simp [H,AllInventory.val]
    exact I.bank_for_house hc
      (fun q qm=>(headT q qm).trans ((le_max_right k r).trans (bh.trans (le_of_eq hh))))
      (fun q qm=>(headS q qm).trans ((le_max_left k r).trans (bh.trans (le_of_eq hh))))
  have notH : v 1 h<max k r := lt_of_not_ge bh
  rcases le_total r k with kr|kr
  · have above : v 1 h≤k := (notH.trans_le (max_le le_rfl kr)).le
    exact I.give_bank sm headS above (fun q qm=>(headT q qm).trans kr)
  · have above : v 1 h≤r := (notH.trans_le (max_le kr le_rfl)).le
    have bank : GiftPays (v 1) ((Z).erase t) B := fun q qm=>(headS q qm).trans kr
    by_cases can : Accepts v 0 (packet p.Y) 1
    · exact I.acceptBank tm can above atomT bank
    obtain ⟨b,mb,j,jn,paid,quote⟩ := I.quoteA
    fin_cases j
    · exact (jn rfl).elim
    · exact (can paid).elim
    · have lt : b≤val (v 0) (hp h g) := quote ▸ (I.housenew.symm ▸ min_le_right _ _)
      exact I.acceptHouse tm hc above atomT bank mb lt paid

end PureGift
end AllocationTheory.Singletons
