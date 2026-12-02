import MinimumMultiplicity.Singletons.SingletonCriteria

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

structure PureGift {v : Market} (p : Pair v) (g h : G) : Prop where
  house : packet p.X 2 = {h}
  donorMem : g∈packet p.X 0
  nextOwner : p.Y = send p.X 2 g
  donorAfter : 2≤((packet p.X 0).erase g).card
  bankWide : 2≤(packet p.X 1).card

namespace PureGift
abbrev R {m : Nat} {w : A→Fin (m+4)→ℝ} (p : @Pair m w) : Finset (Fin (m+4)) := packet p.X 0
abbrev K {m : Nat} {w : A→Fin (m+4)→ℝ} (p : @Pair m w) : Finset (Fin (m+4)) := packet p.X 1
abbrev D {m : Nat} {w : A→Fin (m+4)→ℝ} (p : @Pair m w) (g : Fin (m+4)) := (R p).erase g
abbrev H (h : G) : Finset G := {h}
abbrev hp (h t : G) : Finset G := insert t {h}

variable {v : A → Fin (n+4) → ℝ} {p : @Pair n v} {g h : Fin (n+4)} (I : @PureGift n v p g h)
include I

theorem gOwner : p.X g=0 := (mem_filter.mp I.donorMem).2

theorem hOwner : p.X h=2 :=
  (mem_filter.mp (show h∈packet p.X 2 from I.house.symm ▸ mem_singleton_self h)).2

theorem gh : g≠h := fun e => (by decide : (0:A)≠2) (I.gOwner.symm.trans ((congrArg p.X e).trans I.hOwner))

theorem housenew : packet p.Y 2=hp h g := by
  rw [I.nextOwner,packet_send_to p.X 2 g (by rw [I.gOwner];decide),I.house]

theorem donornew : packet p.Y 0=D p g := by
  rw [I.nextOwner]
  simpa only [I.gOwner] using packet_send_from p.X 2 g (by rw [I.gOwner];decide)

theorem banknew : packet p.Y 1=K p := by
  rw [I.nextOwner,packet_send_unmoved p.X 2 g (by rw [I.gOwner];decide) (by decide : (1:A)≠2)]

theorem oldForm : packet p.X=(![R p,K p,H h]:Pk) := by
  funext i;fin_cases i
  · rfl
  · rfl
  · exact I.house

theorem newForm : packet p.Y=(![D p g,K p,hp h g]:Pk) := by
  funext i;fin_cases i
  · exact I.donornew
  · exact I.banknew
  · exact I.housenew

theorem nonbare_new (i : A) : 2≤(packet p.Y i).card := by
  fin_cases i
  · change 2≤(packet p.Y 0).card
    rw [I.donornew];exact I.donorAfter
  · change 2≤(packet p.Y 1).card
    rw [I.banknew];exact I.bankWide
  · change 2≤(packet p.Y 2).card
    rw [I.housenew];simp [hp,I.gh]

theorem diff : ¬ Same p := by
  rintro ⟨r,e⟩
  have wide := I.nonbare_new (r 2)
  rw [←e 2,I.house,card_singleton] at wide
  omega

theorem donated_mem (t : G) : t∈R p → t≠h :=
  fun tm e => (by decide : (0:A)≠2) (((mem_filter.mp tm).2).symm.trans ((congrArg p.X e).trans I.hOwner))

theorem both_fund (i : A) : v i h≤val (v i) (packet p.X i) := by
  have invoice : v i h ≤ val (v i) (packet p.Y i) := by
    have pay := p.exhaustive.fairY i 2 g (show g∈packet p.Y 2 from I.housenew.symm ▸ mem_insert_self _ _)
    simpa [I.housenew,hp,I.gh,AllInventory.val] using pay
  fin_cases i
  · exact invoice.trans (AllInventory.val_mono _ (fun t=>(p.positive _ t).le)
      (show packet p.Y 0 ⊆ packet p.X 0 by rw [I.donornew];exact erase_subset _ _))
  · change v 1 h≤val (v 1) (packet p.Y 1) at invoice
    change v 1 h≤val (v 1) (packet p.X 1)
    simpa only [I.banknew] using invoice
  · simp [I.house,AllInventory.val]

theorem chosen_is_actual (t : G) (eq : p.Y=send p.X 2 t) : t=g := by
  by_contra ng
  have same := congrFun (I.nextOwner.symm.trans eq) g
  have bad : (2:A)=0 := by simpa [send,Ne.symm ng,I.gOwner] using same
  exact (by decide : (2:A)≠0) bad

theorem paid_gift_is_actual {t : G} (towner : p.X t≠2) (safe : Fair v (send p.X 2 t)) : t=g := by
  rcases p.only _ safe with own|next
  · have eq := congrFun own t
    have xt : p.X t=2 := by simpa [send] using eq.symm
    exact (towner xt).elim
  · exact I.chosen_is_actual t next.symm

theorem rigidA : Rigid v (packet p.X) 0 := by
  obtain ⟨d,x,da,xd,recut,rig,_⟩ := donation_forced p I.diff I.house I.both_fund
  have xg := I.chosen_is_actual x recut
  subst x
  have eq : d=0 := xd.symm.trans I.gOwner
  exact eq ▸ rig

theorem literal_peak :
    (∀ t∈R p,val (v 0) ((R p).erase t)≤val (v 0) (D p g)) ∧
    (∀ i,i≠0 → val (v 0) (packet p.X i)<val (v 0) (D p g)) := by
  have nn : Nonnegative v := fun i z=>(p.positive i z).le
  obtain ⟨t,tR,peak,rich⟩:=rigid_peak nn (packet p.X) 0 I.rigidA
  have own : p.X t=0 := (mem_filter.mp tR).2
  have wider : 2≤width p.X 0 := others_wide p p.oldX (show width p.X 2=1 by simp [width,I.house]) (by decide : (0:A)≠2)
  have fair := valid_gift nn p.oldX (by decide : (0:A)≠2) I.house own wider
    I.both_fund peak (fun k hk=>(rich k hk).le)
  have tg := I.paid_gift_is_actual (by rw [own];decide) fair
  subst t
  exact ⟨peak,rich⟩

theorem gCheapest (t : G) (tR : t∈R p) : v 0 g≤v 0 t := by
  have x := I.literal_peak.1 t tR
  have tprice := AllInventory.val_erase (v 0) t (R p) tR
  have gprice := AllInventory.val_erase (v 0) g (R p) I.donorMem
  linarith

theorem gStrict (t : G) (tR : t∈R p) (tg : t≠g) : v 0 g<v 0 t := by
  refine lt_of_le_of_ne (I.gCheapest t tR) ?_
  intro e
  have p' : val (v 0) {g}=val (v 0) {t} := by simpa only [AllInventory.val,sum_singleton] using e
  exact tg (mem_singleton.mp (p.generic 0 p' ▸ mem_singleton_self g)).symm

theorem donorMoves : packet p.X 0≠packet p.Y 0 := by
  rw [I.donornew]
  intro e
  exact (mem_erase.mp (e ▸ I.donorMem)).1 rfl

theorem houseMoves : packet p.X 2≠packet p.Y 2 := by
  intro e
  have q := I.nonbare_new 2
  rw [←e,I.house,card_singleton] at q
  omega

theorem quoteA :
    ∃ b, BareSpecial.MaximalPotential (AllInventory.rowPrice (Equiv.swap 0 0) v) b ∧
      BareSpecial.AttainsQuote v 0 (packet p.Y) b := by
  obtain ⟨b,max,route⟩:=p.exhaustive.attaining_at_row p.positive p.generic 0 I.donorMoves
  refine ⟨b,max,route.resolve_left ?_⟩
  rintro ⟨j,jn,paid,_⟩
  exact I.rigidA j jn paid

end PureGift

end AllocationTheory.Singletons
