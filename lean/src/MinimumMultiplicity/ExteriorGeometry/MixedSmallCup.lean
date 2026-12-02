import MinimumMultiplicity.ExteriorGeometry.MixedSmallStock
import MinimumMultiplicity.AllocationTheory.ExactSender
import MinimumMultiplicity.AllocationTheory.ChartCoseat
import MinimumMultiplicity.AllocationTheory.ChartCrossing
namespace AllocationTheory.AllInventory.MixedOne
open Finset
variable {k:Nat}
local notation "G" => Fin (k+3)
local notation "V" => Agent→G→ℝ
local notation "B" => Agent→Finset G

def first (Q K P:Finset G) (x:G) : B := ![Q,K,insert x P]
def last (Q K P:Finset G) (x:G) : B := ![insert x Q,K,P]

structure Cup (v:V) (b:Agent→ℝ) (Q K P:Finset G) (x:G) : Prop where
  qx:x∉Q
  px:x∉P
  kx:x∉K
  qp:Q≠P
  state:QuotePair v b (first Q K P x) (last Q K P x)
  small0:FloorAlternate v 0 (first Q K P x) (b 0)
  small2:FloorAlternate v 2 (last Q K P x) (b 2)
  notBig0:¬FloorAlternate v 0 (last Q K P x) (b 0)
  notBig2:¬FloorAlternate v 2 (first Q K P x) (b 2)
  active:Accepts v 1 (first Q K P x) 2

variable {v : Agent → Fin (k+3) → ℝ} {b : Agent → ℝ} {Q K P : Finset (Fin (k+3))} {x : Fin (k+3)}

theorem Cup.first_data (t:Cup (k:=k) v b Q K P x) :
    RigidOn v 2 (first Q K P x) ∧ val (v 2) K<val (v 2) P ∧
    MaxPhysicalHead (v 2) (insert x P) (val (v 2) P) :=
  wider_rigid_of_smaller v t.state 2 1 0 (by decide) (by decide) (by decide)
    P Q K x t.px t.qx t.qp.symm rfl rfl rfl rfl rfl t.small2 t.notBig2

theorem Cup.second_data (t:Cup (k:=k) v b Q K P x) :
    RigidOn v 0 (last Q K P x) ∧ val (v 0) K<val (v 0) Q ∧
    MaxPhysicalHead (v 0) (insert x Q) (val (v 0) Q) :=
  wider_rigid_of_smaller v t.state.flip 0 1 2 (by decide) (by decide) (by decide)
    Q P K x t.qx t.px t.qp rfl rfl rfl rfl rfl t.small0 t.notBig0

theorem Cup.exact0 (t:Cup (k:=k) v b Q K P x) : val (v 0) Q=b 0 := by
  let Z:=first Q K P x;let W:=last Q K P x
  have neq:W 0≠Q:=by intro e; exact t.qx (e ▸ mem_insert_self x Q)
  have miss:Z≠W:=fun e=>neq (congrFun e.symm 0)
  have c:=t.state
  have old:ExhaustivePair v Z W:=⟨c.fullX,c.fairX,c.fullY,c.fairY,miss,c.exclusive⟩
  have paid:val (v 0) Q≤b 0:=rigid_sender_bank_le_maximum v c.pos
    ((row_zero_is_maximal v _).mp (c.max 0)) Q K (insert x P) W old
    neq t.first_data.1 t.active
  obtain ⟨_,_,_,lo,_⟩:=t.small0
  exact le_antisymm paid lo

theorem Cup.sender_exit (t:Cup (k:=k) v b Q K P x) (absent:∀j,last Q K P x j≠Q)
    (Z:B) (full:Full Z) (at0:Z 0=Q) (one:Accepts v 1 Z 1) (two:Accepts v 2 Z 2)
    (s1:¬insert x P⊆Z 1) (s2:¬insert x P⊆Z 2) : False := by
  have val0:val (v 0) (Z 0)=b 0:=at0 ▸ t.exact0
  have cover(j:Agent)(sj:¬insert x P⊆Z j) (T:Finset G) (sub:T⊆Z j)
      (ticket:AtCoseat (first Q K P x) (last Q K P x) (Z 0) T) : val (v 0) T≤b 0 := by
    rcases ticket with ⟨_,⟨n,nt⟩⟩|⟨⟨n,nt⟩,_⟩
    · fin_cases n
      · change Q=T at nt;exact nt ▸ t.exact0.le
      · change K=T at nt;exact nt ▸ (t.second_data.2.1.le.trans t.exact0.le)
      · change insert x P=T at nt; exact (sj (nt ▸ sub)).elim
    · exact (absent n (nt.trans at0)).elim
  have diff:first Q K P x 0≠last Q K P x 0:=by
    intro e;change Q=insert x Q at e;exact t.qx (e.symm ▸ mem_insert_self x Q)
  have a:=exact_old_coseat_guard v t.state 0 1 2 (by decide) (by decide) (by decide)
    Z full val0 (Or.inl diff) two (cover 1 s1)
  have z:=exact_old_coseat_guard v t.state 0 2 1 (by decide) (by decide) (by decide)
    Z full val0 (Or.inl diff) one (cover 2 s2)
  have primary:Accepts v 0 Z 0:=by
    intro j g mem
    fin_cases j
    · exact val_erase_le _ (fun g=>(t.state.pos 0 g).le) _ _ mem
    · exact (val_erase_le _ (fun g=>(t.state.pos 0 g).le) _ _ mem).trans (a.trans val0.ge)
    · exact (val_erase_le _ (fun g=>(t.state.pos 0 g).le) _ _ mem).trans (z.trans val0.ge)
  have ef:EFX v Z:=by intro i;fin_cases i;exact primary;exact one;exact two
  rcases t.state.exclusive Z full ef with eq|eq
  · exact s2 (congrFun eq.symm 2 ▸ (Subset.rfl : insert x P⊆insert x P))
  · exact absent 0 ((congrFun eq.symm 0).trans at0)

end AllocationTheory.AllInventory.MixedOne
