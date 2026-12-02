import MinimumMultiplicity.AllocationTheory.MatchedMoving
import MinimumMultiplicity.AllocationTheory.CertifiedTwo
import MinimumMultiplicity.Singletons.OneBareJoint
import MinimumMultiplicity.AllocationTheory.ReceiptTicketCore
import MinimumMultiplicity.ExteriorGeometry.CycleHead
import MinimumMultiplicity.AllocationTheory.TwoMarksNormalize
import MinimumMultiplicity.ExteriorGeometry.PhysicalRoll

namespace InventoryTheorem.Cycle
open AllocationTheory Finset ValuationTools.FiniteRepricing
open AllocationTheory.AllInventory (val Accepts reorder)

abbrev A := Fin 3
variable {n : Nat}
abbrev width (X : (Fin (n+3) → A)) (i : A) := (packet X i).card
structure Pair (v : (A → Fin (n+3) → ℝ)) where
  X : (Fin (n+3) → A)
  Y : (Fin (n+3) → A)
  positive : Positive v
  generic : Generic v
  exhaustive : AllInventory.ExhaustivePair v (packet X) (packet Y)
  surjX : Function.Surjective X
  surjY : Function.Surjective Y

abbrev Pair.only_packets {v:(A → Fin (n+3) → ℝ)} (p:Pair v) := p.exhaustive.exhaust
theorem Pair.oldX {v:(A → Fin (n+3) → ℝ)} (p:Pair v) : Fair v p.X := fun i j _ g hg=>p.exhaustive.fairX i j g hg
theorem Pair.oldY {v:(A → Fin (n+3) → ℝ)} (p:Pair v) : Fair v p.Y := fun i j _ g hg=>p.exhaustive.fairY i j g hg
theorem packet_full (X : (Fin (n+3) → A)) : AllInventory.Full (packet X) := by
  refine ⟨fun _=>subset_univ _,?_⟩
  intro g _;exact ⟨X g,mem_filter.mpr ⟨mem_univ _,rfl⟩,fun i h=>(mem_filter.mp h).2.symm⟩

theorem packet_efx {v : (A → Fin (n+3) → ℝ)} {X : (Fin (n+3) → A)} (nn : Nonnegative v) (ok : Fair v X) :
    AllInventory.EFX v (packet X) := by
  intro i j g hg
  by_cases ij:i=j
  · subst j;exact AllInventory.val_erase_le _ (nn i) g _ hg
  · exact ok i j ij g hg

def Pair.board {v:(A → Fin (n+3) → ℝ)} (p: Pair v) (side:Bool) : (A → Finset (Fin (n+3))) := if side then packet p.Y else packet p.X

structure Marks {v : (A → Fin (n+3) → ℝ)} (p : Pair v) where
  floor : A→ℝ
  side : A→Bool
  other : A→A
  away : ∀ i,other i≠i
  actual : ∀ i,AllInventory.MaximalPotential (AllInventory.rowPrice (Equiv.swap 0 i) v) (floor i)
  grant : ∀ i,AllInventory.Accepts v i (p.board (side i)) (other i)
  own : ∀ i,floor i≤AllInventory.val (v i) (p.board (side i) i)
  alt : ∀ i,floor i≤AllInventory.val (v i) (p.board (side i) (other i))

def MatchedOutput (v : (A → Fin (n+3) → ℝ)) (i : A) :=
  ∃ b, AllInventory.MaximalPotential (AllInventory.rowPrice (Equiv.swap 0 i) v) b ∧
    ∃ Z : (A → Finset (Fin (n+3))),AllInventory.Full Z ∧ AllInventory.EFX v Z ∧ AllInventory.FloorAlternate v i Z b

theorem marks_of_row_outputs {v : (A → Fin (n+3) → ℝ)} (p : Pair v) (matched : ∀ i,MatchedOutput v i) :
    Nonempty (Marks p) := by
  classical
  have one (i:A) : ∃ (b:ℝ) (s:Bool) (j:A),j≠i ∧
      AllInventory.MaximalPotential (AllInventory.rowPrice (Equiv.swap 0 i) v) b ∧
      AllInventory.Accepts v i (p.board s) j ∧ b≤AllInventory.val (v i) (p.board s i) ∧
      b≤AllInventory.val (v i) (p.board s j) := by
    obtain ⟨b,max,Z,full,ef,j,ji,grant,own,alt⟩:=matched i
    rcases p.only_packets Z full ef with rfl|rfl
    · exact ⟨b,false,j,ji,max,grant,own,alt⟩
    · exact ⟨b,true,j,ji,max,grant,own,alt⟩
  choose b s j ji mx ac ow al using one
  exact ⟨⟨b,s,j,ji,mx,ac,ow,al⟩⟩

theorem Pair.moving_output {v:(A → Fin (n+3) → ℝ)} (p:Pair v) (i:A)
    (move:packet p.X i≠packet p.Y i) : MatchedOutput v i := by
  obtain ⟨b,max,q⟩:=p.exhaustive.attaining_at_row p.positive p.generic i move
  have ready (Z:(A → Finset (Fin (n+3)))) (m:AllInventory.AttainsQuote v i Z b) : AllInventory.FloorAlternate v i Z b := by
    obtain ⟨j,ji,ok,mn⟩:=m
    exact ⟨j,ji,ok,mn ▸ min_le_left _ _,mn ▸ min_le_right _ _⟩
  rcases q with yes|yes
  · exact ⟨b,max,packet p.X,p.exhaustive.fullX,p.exhaustive.fairX,ready _ yes⟩
  · exact ⟨b,max,packet p.Y,p.exhaustive.fullY,p.exhaustive.fairY,ready _ yes⟩

theorem Pair.marks_when_moving {v:(A → Fin (n+3) → ℝ)} (p:Pair v) (move:∀i,packet p.X i≠packet p.Y i) :
    Nonempty (Marks p) := marks_of_row_outputs p (fun i=>p.moving_output i (move i))

def send (X : (Fin (n+3) → A)) (b : A) (x : (Fin (n+3))) : (Fin (n+3) → A) := fun g => if g=x then b else X g

private theorem mem_packet (X : (Fin (n+3) → A)) (g : (Fin (n+3))) (i : A) : g ∈ packet X i ↔ X g=i :=
  ⟨fun h => (mem_filter.mp h).2,fun e => mem_filter.mpr ⟨mem_univ _,e⟩⟩
theorem packet_send_from (X : (Fin (n+3) → A)) (b : A) (x : (Fin (n+3))) (diff : X x ≠ b) :
    packet (send X b x) (X x) = (packet X (X x)).erase x := by
  ext g;simp only [mem_packet,mem_erase]
  by_cases gx : g=x <;> simp [send,gx,Ne.symm diff]
theorem packet_send_to (X : (Fin (n+3) → A)) (b : A) (x : (Fin (n+3))) (diff : X x ≠ b) :
    packet (send X b x) b = insert x (packet X b) := by
  ext g;simp only [mem_packet,mem_insert]
  by_cases gx : g=x <;> simp [send,gx]
theorem packet_send_unmoved (X : (Fin (n+3) → A)) (b : A) (x : (Fin (n+3))) {j : A} (jx : j≠X x) (jb : j≠b) :
    packet (send X b x) j=packet X j := by
  ext g;simp only [mem_packet]
  by_cases gx : g=x <;> simp [send,gx,Ne.symm jb,Ne.symm jx]

end InventoryTheorem.Cycle

namespace InventoryTheorem.Cycle
open AllocationTheory Finset ValuationTools.FiniteRepricing
open AllocationTheory.AllInventory (val Accepts reorder)
variable {n : Nat}
private theorem inP (X : (Fin (n+3) → A)) (g : (Fin (n+3))) (a : A) : g∈packet X a ↔ X g=a :=
  ⟨fun h=>(mem_filter.mp h).2,fun e=>mem_filter.mpr ⟨mem_univ _,e⟩⟩
theorem packet_separates (X : (Fin (n+3) → A)) (sur : Function.Surjective X) : Function.Injective (packet X) := by
  intro i j eq;obtain ⟨g,gg⟩:=sur i
  exact gg.symm.trans ((inP _ _ _).mp (eq ▸ (inP _ _ _).mpr gg))
set_option maxHeartbeats 1000000 in
private theorem cycleRotate : ∀ f : A→A,Function.Bijective f → (∀i,f i≠i) → ∀ i j : A,j≠i→j≠f i→
    ∃ q:A→A,Function.Bijective q ∧ (∃ t,q t≠t) ∧ (∃ t,q t≠f t) ∧
        ∀ t,q t=t ∨ q t=f t ∨ (t=i ∧ q t=j) := by decide

theorem cycle_options {v:(A → Fin (n+3) → ℝ)} (p:Pair v) (r:Equiv.Perm A) (mov:∀i,r i≠i)
    (cy : ∀j,packet p.Y j=packet p.X (r j))
    (i j : A) : Accepts v i (packet p.X) j ↔ j=i ∨ j=r i := by
  have nn : Nonnegative v := fun s t=>(p.positive s t).le
  have own (t:A) : Accepts v t (packet p.X) t := packet_efx nn p.oldX t
  have board : packet p.Y = reorder (packet p.X) r := funext cy
  have rot (t:A) : Accepts v t (packet p.X) (r t) :=
    (AllInventory.accepts_reorder v t _ r t).mp (board ▸ (packet_efx nn p.oldY t))
  constructor
  · intro ac;by_contra! diff
    obtain ⟨q,bij,⟨t,t1⟩,⟨s,s1⟩,ok⟩:=cycleRotate r r.bijective mov i j diff.1 diff.2
    let e:=Equiv.ofBijective q bij
    have grant (k:A) : Accepts v k (packet p.X) (e k) := by
      change Accepts v k (packet p.X) (q k);rcases ok k with eq|eq|⟨rfl,eq⟩
      · rw [eq];exact own k
      · rw [eq];exact rot k
      · rw [eq];exact ac
    rcases p.only_packets _ (AllInventory.full_reorder _ (packet_full p.X) e)
        (AllInventory.fair_reordered v _ e grant) with same|same
    · exact t1 (packet_separates _ p.surjX (congrFun same t))
    · exact s1 (packet_separates _ p.surjX ((congrFun same s).trans (cy s)))
  · rintro (s|s) <;> rw [s]
    · exact own i
    · exact rot i

theorem cycle_quote {v:(A → Fin (n+3) → ℝ)} (p:Pair v) (m:Marks p) (r:Equiv.Perm A) (mov:∀i,r i≠i)
    (cy : ∀j,packet p.Y j=packet p.X (r j))
    (i j:A) (seat : j=i ∨ j=r i) : m.floor i≤val (v i) (packet p.X j) := by
  let e : Equiv.Perm A := if m.side i then r else Equiv.refl _
  have B : p.board (m.side i) = reorder (packet p.X) e := by
    cases hs:m.side i
    · simp [e,Pair.board,hs];rfl
    · simp [e,Pair.board,hs];exact funext cy
  have ac : Accepts v i (packet p.X) (e (m.other i)) :=
    (AllInventory.accepts_reorder v i _ e _).mp (B ▸ m.grant i)
  have old : e i=i ∨ e i=r i := by cases hs:m.side i <;>simp [e,hs]
  have alt := (cycle_options p r mov cy _ _).mp ac
  have diff : e (m.other i)≠e i := fun same=>m.away i (e.injective same)
  have own := m.own i;have altpay:=m.alt i
  rw [B] at own altpay
  change m.floor i≤val (v i) (packet p.X (e i)) at own
  change m.floor i≤val (v i) (packet p.X (e (m.other i))) at altpay
  rcases (show j=e i ∨ j=e (m.other i) from by
    rcases old with E|E <;> rcases alt with F|F <;> rcases seat with S|S <;> grind) with eq|eq
  · exact eq ▸ own
  · exact eq ▸ altpay

theorem board_cap {v:(A → Fin (n+3) → ℝ)} (p:Pair v) (m:Marks p) (i j k:A) (ij:i≠j) (ik:i≠k) (jk:j≠k)
    (T:(A → Finset (Fin (n+3)))) (ft:AllInventory.Full T) (grant:Accepts v j T j) :
    val (v i) (T i)≤m.floor i ∨ val (v i) (T k)≤m.floor i :=
  AllInventory.row_one_outsider_price_cap v p.positive i k j ik ij jk.symm T ft (m.actual i) grant

end InventoryTheorem.Cycle

namespace InventoryTheorem.Cycle
open AllocationTheory ValuationTools.FiniteRepricing Finset AllocationTheory.AllInventory
variable {n : Nat}
def Pair.flip {v:(A → Fin (n+3) → ℝ)} (p: Pair v) : Pair v := ⟨p.Y,p.X,p.positive,p.generic,p.exhaustive.swap,p.surjY,p.surjX⟩
theorem Pair.board_flip {v:(A → Fin (n+3) → ℝ)} (p : Pair v) (z : Bool) : p.flip.board (!z)=p.board z := by cases z <;> rfl
def Marks.flip {v:(A → Fin (n+3) → ℝ)} {p: Pair v} (m : Marks p) : Marks p.flip where
  floor := m.floor
  side := fun i=> !(m.side i)
  other := m.other
  away := m.away
  actual := m.actual
  grant := fun i=>by rw [p.board_flip];exact m.grant i
  own := fun i=>by rw [p.board_flip];exact m.own i
  alt := fun i=>by rw [p.board_flip];exact m.alt i

end InventoryTheorem.Cycle
namespace InventoryTheorem.Cycle.AllCycles
open AllocationTheory ValuationTools.FiniteRepricing Finset AllocationTheory.AllInventory
section names
variable {k:Nat}
local notation "Go" => Fin (k+3)
local notation "Pay" => (Agent → Go → ℝ)
local notation "Bills" => (Agent → Finset Go)

private theorem trio : ∀ i j t:Agent,i≠j→i≠t→j≠t→Function.Bijective (![i,j,t]:Agent→Agent) := by decide
theorem native_head (v:Pay) (hp:AllInventory.Positive v) (floor:Agent→ℝ)
    (actual:∀ j,MaximalPotential (AllInventory.rowPrice (Equiv.swap 0 j) v) (floor j))
    (X Y:Bills) (old:ExhaustivePair v X Y) (j i t:Agent) (ji:j≠i) (jt:j≠t) (it:i≠t)
    (miss:Y j≠X j) (high:floor j<val (v j) (X j)) (low:floor j≤val (v j) (X t))
    (alt:Accepts v t X i) (pop:2≤(X i).card) {hQ hP:ℝ}
    (aQ:MaxPhysicalHead (v i) (X j) hQ) (aP:MaxPhysicalHead (v i) (X i) hP) : hP<hQ := by
  let r : Equiv.Perm Agent:=Equiv.ofBijective (![j,i,t]:Agent→Agent) (trio _ _ _ ji jt it)
  let u:=AllInventory.rowPrice r v
  let X':=reorder X r
  let Y':=reorder Y r
  have E:(![X j,X i,X t]:Bills)=X':=by funext h;fin_cases h <;>rfl
  have old' : ExhaustivePair u (![X j,X i,X t]:Bills) Y' := by rw [E];exact old.relabel r
  have a : Accepts u 2 ![X j,X i,X t] 1 := by rw [E];exact (rigid_accepts_row_rename ..).mpr alt
  have mx:MaximalPotential u (floor j):=maximal_same_primary_reorder v (Equiv.swap 0 j) r (Equiv.swap_apply_left ..) (actual j)
  exact AllocationTheory.AllInventory.coacceptor_head_domination u (fun s=>hp (r s)) mx _ _ _ Y' old' miss high low a pop aQ aP
end names
variable {n : Nat}

structure Stock {v:(A → Fin (n+3) → ℝ)} (p:Pair v) (M:Marks p) where
  rot : Equiv.Perm A
  moves : ∀ i,rot i≠i
  cycle : ∀j, packet p.Y j=packet p.X (rot j)
  wide : ∀j,2≤width p.X j

variable {v:(A → Fin (n+3) → ℝ)} {p:Pair v} {M:Marks p}
private theorem turns : ∀ f:A→A,Function.Bijective f→(∀i,f i≠i)→∀i,
    f i≠i ∧ f (f i)≠i ∧ f i≠f (f i) ∧ f (f (f i))=i := by decide
theorem Stock.steps (C:Stock p M) (i:A) : C.rot i≠i ∧ C.rot (C.rot i)≠i ∧
     C.rot i≠C.rot (C.rot i) ∧ C.rot (C.rot (C.rot i))=i :=
  turns C.rot C.rot.bijective C.moves i
private abbrev P (p:Pair v) := packet p.X
def High (C:Stock p M) (i:A) := val (v i) (P p i)<val (v i) (P p (C.rot i))
theorem Stock.neq (C:Stock p M) (i:A) : val (v i) (P p i)≠val (v i) (P p (C.rot i)) :=
  fun eq=>C.moves i ((InventoryTheorem.Cycle.packet_separates _ p.surjX (p.generic i eq)).symm)

theorem Stock.dir_prev (C:Stock p M) (i:A) (hi:High C (C.rot (C.rot i)))
    {c x:ℝ} (self:MaxPhysicalHead (v i) (P p i) c)
    (nxt:MaxPhysicalHead (v i) (P p (C.rot i)) x) : x<c := by
  let j:=C.rot (C.rot i)
  let t:=C.rot i
  have h:=C.steps i
  have rj:C.rot j=i:=h.2.2.2
  have rev:=p.exhaustive.swap
  have uu:packet p.X j≠packet p.Y j:=by
    rw [C.cycle,rj];exact (InventoryTheorem.Cycle.packet_separates _ p.surjX).ne h.2.1
  have low:M.floor j≤val (v j) (packet p.Y t):=by
    rw [C.cycle];exact InventoryTheorem.Cycle.cycle_quote p M C.rot C.moves C.cycle j j (Or.inl rfl)
  have grant:Accepts v t (packet p.Y) i:=by
    have e:packet p.Y=reorder (P p) C.rot:=funext C.cycle
    rw [e];apply (accepts_reorder ..).mpr
    exact (InventoryTheorem.Cycle.cycle_options p C.rot C.moves C.cycle t t).mpr (Or.inl rfl)
  have high:M.floor j<val (v j) (packet p.Y j):=by
    rw [C.cycle];exact (InventoryTheorem.Cycle.cycle_quote p M C.rot C.moves C.cycle j j (Or.inl rfl)).trans_lt hi
  apply native_head v p.positive M.floor M.actual (packet p.Y) (P p) rev j i t
    h.2.1 h.2.2.1.symm h.1.symm uu high low grant
  · rw [C.cycle];exact C.wide _
  · rw [C.cycle,rj];exact self
  · rw [C.cycle];exact nxt

theorem Stock.dir_next (C:Stock p M) (i:A) (lo:¬High C (C.rot i))
    {c x:ℝ} (self:MaxPhysicalHead (v i) (P p i) c)
    (nxt:MaxPhysicalHead (v i) (P p (C.rot i)) x) : c<x := by
  let j:=C.rot i
  let t:=C.rot (C.rot i)
  have h:=C.steps i
  have rt:C.rot t=i:=h.2.2.2
  have uu:packet p.Y j≠P p j:=by
    rw [C.cycle];exact (InventoryTheorem.Cycle.packet_separates _ p.surjX).ne (C.moves j)
  have low:M.floor j≤val (v j) (P p t):=InventoryTheorem.Cycle.cycle_quote p M C.rot C.moves C.cycle j _ (Or.inr rfl)
  have high:M.floor j<val (v j) (P p j):=
    low.trans_lt (lt_of_le_of_ne (le_of_not_gt lo) (C.neq j).symm)
  have grant : Accepts v t (P p) i :=
    (InventoryTheorem.Cycle.cycle_options p C.rot C.moves C.cycle t i).mpr (Or.inr rt.symm)
  exact native_head v p.positive M.floor M.actual (P p) (packet p.Y) p.exhaustive j i t
    h.1 h.2.2.1 h.2.1.symm uu high low grant (C.wide i) nxt self

theorem Stock.uniform (C:Stock p M) : (∀i,High C i) ∨ ∀i,¬High C i := by
  classical
  have no (i:A) : High C (C.rot (C.rot i)) → High C (C.rot i) := by
    intro hi;by_contra lo
    have pop (j:A):(P p j).Nonempty:=card_pos.mp (lt_of_lt_of_le (by decide : 0<2) (C.wide j))
    obtain ⟨a,ma⟩:=max_physical_head_exists (v i) (P p i) (pop i)
    obtain ⟨b,mb⟩:=max_physical_head_exists (v i) (P p (C.rot i)) (pop _)
    exact (C.dir_prev i hi ma mb).not_gt (C.dir_next i lo ma mb)
  by_cases some : ∃i,High C i
  · left;obtain ⟨i,hi⟩:=some;intro j
    have all : ∀f:A→A,Function.Bijective f→(∀i,f i≠i)→∀i j,j=i ∨ j=f i ∨ j=f (f i) := by decide
    rcases all C.rot C.rot.bijective C.moves i j with rfl|rfl|rfl
    · exact hi
    · apply no i;apply no (C.rot i);rwa [(C.steps i).2.2.2]
    · apply no (C.rot i);rwa [(C.steps i).2.2.2]
  · right;push Not at some;exact some

variable {v:(A → Fin (n+3) → ℝ)} {p:Pair v} {M:Marks p}
private abbrev pk (p:Pair v) := packet p.X

theorem Stock.no_swap (C:Stock p M) (hi:∀i,High C i) (g:A→(Fin (n+3)))
    (mem:∀i,g i∈pk p i) (up:∀i,v i (g i)<v i (g (C.rot i))) (i:A) :
    v (C.rot i) (g i)≤v (C.rot i) (g (C.rot i)) := by
  by_contra! better
  let j:=C.rot i;let t:=C.rot j;let q:=Equiv.swap i j
  have st:=C.steps i
  have ff:=packet_full p.X
  have qt : q t=t:=Equiv.swap_apply_of_ne_of_ne st.2.1 st.2.2.1.symm
  have qi : q i=j:=Equiv.swap_apply_left ..
  have qj : q j=i:=Equiv.swap_apply_right ..
  have paid : Accepts v i (roll (pk p) g q) i := by
    apply accepts_roll p.positive _ ff g mem q i (packet_efx (fun a z=>(p.positive a z).le) p.oldX i)
    · rw [qi];exact (up i).le
    · intro l li;by_cases lj:l=j
      · subst l;rw [qj];exact (up i).le
      · rw [show q l=l from Equiv.swap_apply_of_ne_of_ne li lj]
  have low := InventoryTheorem.Cycle.cycle_quote p M C.rot C.moves C.cycle j j (Or.inl rfl)
  have oldHigh : M.floor j<val (v j) (pk p t) :=low.trans_lt (hi j)
  have bill1:=roll_bills (v j) _ ff g mem q j;rw [qj] at bill1
  have bill2:=roll_bills (v j) _ ff g mem q t;rw [qt] at bill2
  have cap:=InventoryTheorem.Cycle.board_cap p M j i t st.1 st.2.2.1 st.2.1.symm _ (roll_full _ ff g mem q) paid
  change M.floor j≤val (v j) (pk p j) at low
  change v j (g j)<v j (g i) at better
  rcases cap with no|no <;>linarith

theorem Stock.rotation_exit (C:Stock p M) (hi:∀i,High C i) : False := by
  classical
  let P:=pk p
  let r:=C.rot
  have nn (j:A): (P j).Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0<2) (C.wide j))
  have witness (i:A) : ∃ (g:(Fin (n+3))) (a b:ℝ),g∈P i ∧val (v i) ((P i).erase g)=a ∧
    MaxPhysicalHead (v i) (P i) a ∧ MaxPhysicalHead (v i) (P (r i)) b := by
    obtain ⟨a,ma⟩:=max_physical_head_exists (v i) (P i) (nn _)
    obtain ⟨b,mb⟩:=max_physical_head_exists (v i) (P (r i)) (nn _)
    obtain ⟨g,gg,ge⟩:=ma.1
    exact ⟨g,a,b,gg,ge,ma,mb⟩
  choose g a b mem spend own succ using witness
  have inverted (i:A):b i<a i:=C.dir_prev i (hi _) (own i) (succ i)
  have up (i:A):v i (g i)<v i (g (r i)):=by
    have yf:val (v i) ((P (r i)).erase (g (r i)))+v i (g (r i))=val (v i) (P (r i)):=sum_erase_add _ _ (mem _)
    have xf:val (v i) ((P i).erase (g i))+v i (g i)=val (v i) (P i):=sum_erase_add _ _ (mem _)
    have trueG:val (v i) (P i)<val (v i) (P (r i)):=hi i
    linarith [(succ i).2 _ (mem _),spend i,inverted i]
  have lowitem (i:A):v i (g (r (r i)))≤v i (g i):=by
    have t:=C.no_swap hi g mem up (r (r i))
    have step:r (r (r i))=i:=(C.steps i).2.2.2
    change v (r (r (r i))) (g (r (r i)))≤ v (r (r (r i))) (g (r (r (r i)))) at t
    rwa [step] at t
  have reject (i:A):val (v i) (P (r (r i)))<a i:=by
    have st:=C.steps i
    have bad : ¬Accepts v i P (r (r i)) :=fun paid=>
      ((InventoryTheorem.Cycle.cycle_options p r C.moves C.cycle i (r (r i))).mp paid).elim st.2.1 st.2.2.1.symm
    unfold Accepts at bad;push Not at bad
    obtain ⟨j,t,gt,above⟩:=bad
    have layout : j=i ∨ j=r i ∨ j=r (r i) := by
      have all:∀f:A→A,Function.Bijective f→(∀i,f i≠i)→∀i j,j=i ∨ j=f i ∨ j=f (f i):=by decide
      exact all r r.bijective C.moves i j
    rcases layout with e|e|e <;> subst j
    · exact above.trans_le ((own i).2 t gt)
    · exact above.trans_le (((succ i).2 t gt).trans (inverted i).le)
    · exact False.elim ((val_erase_le _ (fun z=>(p.positive i z).le) _ _ gt).not_gt above)
  have ff:=packet_full p.X
  let Z:=roll P g r
  have fz:Full Z:=roll_full _ ff g mem r
  have fair: EFX v Z:=by
    intro i j t tm
    have step:r (r (r i))=i:=(C.steps i).2.2.2
    have newprice:=roll_bills (v i) P ff g mem r i
    have grow : val (v i) (P i)≤val (v i) (Z i):=by dsimp only [Z];linarith [up i]
    by_cases self:j=i
    · subst j;exact val_erase_le _ (fun z=>(p.positive i z).le) _ _ tm
    by_cases next:j=r i
    · subst j;obtain ⟨x,hx,cash⟩:=roll_heads_fall (v i) P ff g mem r (r i) ((lowitem i).trans (up i).le) t tm
      exact cash.trans ((packet_efx (fun a z=>(p.positive a z).le) p.oldX i (r i) x hx).trans grow)
    have last:j=r (r i):=by
      have all:∀f:A→A,Function.Bijective f→(∀i,f i≠i)→∀i j,j=i ∨ j=f i ∨ j=f (f i):=by decide
      exact ((all r r.bijective C.moves i j).resolve_left self).resolve_left next
    subst j
    have ch:=roll_bills (v i) P ff g mem r (r (r i));rw [step] at ch
    have cost:val (v i) ((P i).erase (g i))+v i (g i)=val (v i) (P i):=sum_erase_add _ _ (mem i)
    have bound:val (v i) (Z (r (r i)))≤val (v i) (P i):=by
      dsimp only [Z];linarith [reject i,spend i,p.positive i (g (r (r i)))]
    exact (val_erase_le _ (fun z=>(p.positive i z).le) _ _ tm).trans (bound.trans grow)
  rcases p.only_packets Z fz fair with old|next
  · have x:g (r 0)∈Z 0:=mem_insert_self _ _
    rw [old] at x;exact C.moves 0 ((marked_mem_iff ff g mem _ 0).mp x)
  · have retain : ((P 0).erase (g 0)).Nonempty:=by
      apply card_pos.mp;rw [card_erase_of_mem (mem 0)];have t:=C.wide 0;change 2≤(P 0).card at t;omega
    obtain ⟨x,hx⟩:=retain
    have inZ : x∈Z 0:=mem_insert_of_mem hx
    rw [next,C.cycle] at inZ
    exact disjoint_left.mp (full_disjoint P ff (C.moves 0).symm) (mem_erase.mp hx).2 inZ

def Stock.reverse {v:(A → Fin (n+3) → ℝ)} {p:Pair v} {M:Marks p} (C:Stock p M) : Stock p.flip M.flip where
  rot:=C.rot.symm
  moves:=fun i h=>C.moves i (by simpa using (congrArg C.rot h).symm)
  cycle:=fun i=>by change packet p.X i=packet p.Y (C.rot.symm i);simpa using (C.cycle (C.rot.symm i)).symm
  wide:=fun i=>by change 2≤(packet p.Y i).card;rw [C.cycle];exact C.wide _

theorem Stock.exit {v:(A → Fin (n+3) → ℝ)} {p:Pair v} {M:Marks p} (C:Stock p M) : False := by
  rcases C.uniform with up|down
  · exact C.rotation_exit up
  · apply C.reverse.rotation_exit
    intro i
    change val (v i) (packet p.Y i)<val (v i) (packet p.Y (C.rot.symm i))
    rw [C.cycle,C.cycle,C.rot.apply_symm_apply]
    exact lt_of_le_of_ne (le_of_not_gt (down i)) (C.neq i).symm

theorem impossible {v:(A → Fin (n+3) → ℝ)} (p:Pair v) (r:Equiv.Perm A)
    (mov:∀i,r i≠i) (cy:∀j,packet p.Y j=packet p.X (r j))
    (wide:∀j,2≤width p.X j) : False := by
  obtain ⟨M⟩:=p.marks_when_moving (fun i eq=>mov i ((packet_separates _ p.surjX) ((cy i).symm.trans eq.symm)))
  exact (⟨r,mov,cy,wide⟩:Stock p M).exit
end InventoryTheorem.Cycle.AllCycles

namespace InventoryTheorem.Cycle
open Finset AllocationTheory AllocationTheory.AllInventory ValuationTools.FiniteRepricing

theorem exhaustive_cycle_impossible {n:Nat} {v:A → Fin (n+3) → ℝ}
    (pos:AllInventory.Positive v) (generic:∀i,DistinctRow (v i))
    {X Y:A → Finset (Fin (n+3))} (stock:ExhaustivePair v X Y)
    (r:Equiv.Perm A) (mov:∀i,r i≠i) (cy:∀j,Y j=X (r j))
    (wide:∀j,2≤(X j).card):False:=by
  let U:=physicalOwner X stock.fullX
  let V:=physicalOwner Y stock.fullY
  have a : packet U=X := funext (physical_packet X stock.fullX)
  have b : packet V=Y := funext (physical_packet Y stock.fullY)
  have sur (W : A → Finset (Fin (n+3))) (F : Fin (n+3) → A) (wp : packet F=W)
      (pop : ∀ i : A,(W i).Nonempty) : Function.Surjective F := by
    intro i
    obtain ⟨g,gg⟩ := pop i
    have H : g∈packet F i := by rw [wp];exact gg
    exact ⟨g,(Finset.mem_filter.mp H).2⟩
  have non (i : A) : (X i).Nonempty := Finset.card_pos.mp (by have := wide i; omega)
  let p : Pair v := ⟨U,V,pos,generic,by rw [a,b];exact stock,
    sur X U a non,sur Y V b (fun i=>cy i ▸ non (r i))⟩
  apply AllCycles.impossible p r mov
  · intro i
    change packet V i = packet U (r i)
    rw [b,a]
    exact cy i
  · intro i
    change 2 ≤ (packet U i).card
    rw [a]
    exact wide i

theorem weak_three_of_cycle {m:Nat} (hm:3≤m) (v:A→Fin m→ℝ) (nn:Nonnegative v)
    {X Y:Fin m→A} (ne:X≠Y) (fx:Fair v X) (fy:Fair v Y) (r:Equiv.Perm A)
    (mov:∀i,r i≠i) (cy:∀i,packet Y i=packet X (r i)) : 3≤count v:=by
  classical
  by_cases eq:m=3
  · subst m; exact Singletons.three_at_three v nn
  obtain ⟨k,rfl⟩ : ∃k,m=k+4:=⟨m-4,by omega⟩
  by_contra! small
  obtain ⟨u,pos,gen,ord⟩:=pricing v nn
  have two:=AllInventory.at_least_two_all_rungs (by omega : 3≤k+4) u (fun j g=>(pos j g).le)
  have eq:fairMaps u=fairMaps v:=eq_of_subset_of_card_le (inclusion v u ord)
    (show (fairMaps v).card≤(fairMaps u).card from (by omega : count v≤count u))
  have memEquiv (w:A→Fin (k+4)→ℝ) (Z:Fin (k+4)→A):Z∈fairMaps w↔Fair w Z:=by simp [fairMaps]
  have ux:Fair u X:=(memEquiv u X).mp (eq ▸ (memEquiv v X).mpr fx)
  have uy:Fair u Y:=(memEquiv u Y).mp (eq ▸ (memEquiv v Y).mpr fy)
  have only:∀Z,Fair u Z→Z=X ∨ Z=Y:=fun Z h=>Singletons.only_of_small ne fx fy small Z
    ((memEquiv v Z).mp (eq.symm ▸ (memEquiv u Z).mpr h))
  let p:Singletons.Pair u:=⟨X,Y,ne,pos,gen,ux,uy,only⟩
  have stock:AllInventory.ExhaustivePair u (packet X) (packet Y):=
    ⟨packet_full X,packet_efx (fun i g=>(pos i g).le) ux,
     packet_full Y,packet_efx (fun i g=>(pos i g).le) uy,
     fun h=>ne (Singletons.packet_inj h),p.only_packets⟩
  apply exhaustive_cycle_impossible (n:=k+1) pos gen stock r mov cy
  intro i
  have hit := p.surjX i
  obtain ⟨g,gg⟩:=hit
  have yes : 0<(packet X i).card:=card_pos.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,gg⟩⟩
  by_contra! less
  have one:(packet X i).card=1:=by omega
  exact (not_le_of_gt small) (Singletons.weak_three_of_one_bare (by omega) v nn fx i one)
end InventoryTheorem.Cycle
