import MinimumMultiplicity.Singletons.OneBareJoint
import MinimumMultiplicity.Sharpness
import MinimumMultiplicity.AllocationTheory.MatchedMoving

namespace AllocationTheory.MinimumTransfer
open Finset ValuationTools.FiniteRepricing
open AllocationTheory.AllInventory (Agent)

def NonbareExit : Prop :=
  ∀ (k : Nat) (v : Agent → Fin (k+4) → ℝ) (p : Singletons.Pair v),
    (∀ i, 2 ≤ (packet p.X i).card) →
    (∀ i, 2 ≤ (packet p.Y i).card) → False

theorem pair_of_small (k : Nat) (v : Agent → Fin (k+4) → ℝ)
    (pos : Positive v) (gen : Generic v) (small : count v < 3) :
    Nonempty (Singletons.Pair v) := by
  classical
  have two := AllInventory.at_least_two_all_rungs (by omega : 3 ≤ k+4) v
    (fun i g => (pos i g).le)
  have bound : 2 ≤ (fairMaps v).card := two
  obtain ⟨X,Y,x,y,ne⟩ := Finset.one_lt_card_iff.mp
    (by omega : 1 < (fairMaps v).card)
  have fx : Fair v X := (mem_filter.mp x).2
  have fy : Fair v Y := (mem_filter.mp y).2
  exact ⟨⟨X,Y,ne,pos,gen,fx,fy,Singletons.only_of_small ne fx fy small⟩⟩

theorem retain_exact_menu {m : Nat} (hm : 3≤m)
    {v w : Agent → Fin m → ℝ} (ref : Preserves v w) (pos : Positive w)
    (few : count v < 3) : fairMaps w = fairMaps v := by
  have sub := inclusion v w ref
  have lo : 2 ≤ (fairMaps w).card :=
    AllInventory.at_least_two_all_rungs hm w (fun i g => (pos i g).le)
  have hi : (fairMaps v).card < 3 := few
  exact Finset.eq_of_subset_of_card_le sub (by omega)

theorem retain_named {m : Nat} (hm : 3≤m)
    {v w : Agent → Fin m → ℝ} (ref : Preserves v w) (pos : Positive w)
    (few : count v < 3) {X : Fin m → Agent} (fx : Fair v X) : Fair w X := by
  classical
  have mx : X ∈ fairMaps v := mem_filter.mpr ⟨mem_univ _,fx⟩
  have same := retain_exact_menu hm ref pos few
  rw [←same] at mx
  exact (mem_filter.mp mx).2

theorem nonbare_of_small (k : Nat) (v : Agent → Fin (k+4) → ℝ)
    (pos : Positive v) {X : Fin (k+4) → Agent} (fx : Fair v X)
    (small : count v < 3) (i : Agent) : 2 ≤ (packet X i).card := by
  have nn : Nonnegative v := fun a g => (pos a g).le
  have some : (packet X i).Nonempty :=
    AllInventory.nonempty_receipts (k:=k+1) v pos (packet X)
      (Singletons.packet_full X) (Singletons.packet_efx nn fx) i
  have term : (packet X i).card ≠ 1 := fun bare =>
    (not_le_of_gt small) (Singletons.weak_three_of_one_bare (by omega) v nn fx i bare)
  have nz := Finset.card_pos.mpr some
  omega

theorem nonbare_size (k : Nat) {v : Agent → Fin (k+4) → ℝ}
    (p : Singletons.Pair v) (wide : ∀ i, 2 ≤ (packet p.X i).card) : 6 ≤ k+4 := by
  have full := Singletons.width_sum p.X
  rw [Fin.sum_univ_three] at full
  simp only [Singletons.width] at full
  have a := wide 0; have b := wide 1; have c := wide 2
  omega

theorem positive_lower (exit : NonbareExit) (k : Nat) (v : Agent → Fin (k+4) → ℝ)
    (pos : Positive v) (gen : Generic v) : 3 ≤ count v := by
  by_contra! small
  obtain ⟨p⟩ := pair_of_small k v pos gen small
  exact exit k v p (nonbare_of_small k v pos p.oldX small)
    (nonbare_of_small k v pos p.oldY small)

theorem weak_lower_fin (exit : NonbareExit) (k : Nat) (v : Agent → Fin (k+4) → ℝ)
    (nn : Nonnegative v) : 3 ≤ count v :=
  (threshold_iff (A:=Agent) (G:=Fin (k+4)) 3).mpr
    (fun w pos gen => positive_lower exit k w pos gen) v nn

section Relabel
variable {G H : Type} [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
def pull (e : G ≃ H) (v : Agent → H → ℝ) : Agent → G → ℝ :=
  fun i g => v i (e g)

private theorem map_packet (e : G ≃ H) (X : H → Agent) (i : Agent) :
    (packet (X ∘ e) i).map e.toEmbedding = packet X i := by
  ext g
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_map.mp h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
  · intro h
    obtain ⟨a,rfl⟩ := e.surjective g
    exact mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,rfl⟩

private theorem packet_pay (e : G ≃ H) (v : Agent → H → ℝ) (i : Agent) (S : Finset G) :
    payment (pull e v) i S = payment v i (S.map e.toEmbedding) := by
  simp [pull,payment,ValuationTools.TwoCuts.val]

theorem old_fair (e : G ≃ H) (v : Agent → H → ℝ) {X : H → Agent}
    (fx : Fair (pull e v) (X ∘ e)) : Fair v X := by
  intro i j ij g mg
  obtain ⟨a,ha,eqa⟩ := mem_map.mp ((map_packet e X j).symm ▸ mg)
  have h := fx i j ij a ha
  rw [packet_pay, packet_pay, Finset.map_erase, map_packet, map_packet, eqa] at h
  exact h

theorem fair_pull (e : G ≃ H) (v : Agent → H → ℝ) {X : H → Agent}
    (fx : Fair v X) : Fair (pull e v) (X ∘ e) := by
  intro i j ij g mg
  have h : e g ∈ packet X j :=
    (map_packet e X j) ▸ Finset.mem_map.mpr ⟨g,mg,rfl⟩
  rw [packet_pay, packet_pay, Finset.map_erase, map_packet, map_packet]
  exact fx i j ij (e g) h

theorem count_pull_le (e : G ≃ H) (v : Agent → H → ℝ) : count (pull e v) ≤ count v := by
  classical
  let recover (X : G → Agent) : H → Agent := X ∘ e.symm
  have back (X : G → Agent) : recover X ∘ e = X := by funext i; simp [recover]
  let f (X : ↥(fairMaps (pull e v))) : ↥(fairMaps v) := ⟨recover X.val,
    mem_filter.mpr ⟨mem_univ _,old_fair e v (by rw [back]; exact (mem_filter.mp X.property).2)⟩⟩
  have inj : Function.Injective f := by
    intro X Y q
    apply Subtype.ext
    have eq := congrArg Subtype.val q
    rw [←back X.val,←back Y.val]
    exact congrArg (fun z : H → Agent => z ∘ e) eq
  simpa only [count,Fintype.card_coe] using Fintype.card_le_of_injective f inj

theorem count_pull_eq (e : G ≃ H) (v : Agent → H → ℝ) :
    count (pull e v) = count v := by
  have undo : pull e.symm (pull e v) = v := by
    funext i g
    simp [pull]
  apply le_antisymm (count_pull_le e v)
  have rev := count_pull_le e.symm (pull e v)
  rw [undo] at rev
  exact rev

theorem weak_of_singleton (v : Agent → H → ℝ)
    (hm : 3 ≤ Fintype.card H) (nn : Nonnegative v)
    {X : H → Agent} (fx : Fair v X) (i : Agent) (bare : (packet X i).card = 1) :
    3 ≤ count v := by
  let e := (Fintype.equivFin H).symm
  have mapped := congrArg Finset.card (map_packet e X i)
  have b : (packet (X ∘ e) i).card = 1 := by
    simpa only [Finset.card_map,bare] using mapped
  exact (Singletons.weak_three_of_one_bare hm (pull e v) (fun a g => nn a (e g))
    (fair_pull e v fx) i b).trans (count_pull_le e v)
end Relabel

theorem weak_lower (exit : NonbareExit) (G : Type) [Fintype G] [DecidableEq G]
    (large : 4 ≤ Fintype.card G) (v : Agent → G → ℝ) (nn : Nonnegative v) : 3 ≤ count v := by
  let k := Fintype.card G - 4
  have eq : k+4 = Fintype.card G := by dsimp [k]; omega
  let e : Fin (k+4) ≃ G := Fintype.equivOfCardEq (by simpa using eq)
  have nn' : Nonnegative (pull e v) := fun i g => nn i (e g)
  exact (weak_lower_fin exit k (pull e v) nn').trans (count_pull_le e v)

theorem exact_of_upper (exit : NonbareExit) (G : Type) [Fintype G] [DecidableEq G]
    (large : 4 ≤ Fintype.card G) (upper : 3 ∈ allCounts Agent G) :
    IsLeast (allCounts Agent G) 3 := by
  refine ⟨upper,?_⟩
  rintro n ⟨v,nn,rfl⟩
  exact weak_lower exit G large v nn

theorem exact_of_nonbare (exit : NonbareExit) (G : Type) [Fintype G] [DecidableEq G]
    (large : 4 ≤ Fintype.card G) : IsLeast (allCounts Agent G) 3 := by
  exact exact_of_upper exit G large (Sharpness.three_mem_allCounts G large)

theorem physical_exhaustive {k : Nat} {v : Agent → Fin (k+4) → ℝ}
    (p : Singletons.Pair v) :
    AllInventory.ExhaustivePair (k:=k+1) v (packet p.X) (packet p.Y) := by
  have nn : Nonnegative v := fun i g => (p.positive i g).le
  exact ⟨Singletons.packet_full p.X, Singletons.packet_efx nn p.oldX,
     Singletons.packet_full p.Y, Singletons.packet_efx nn p.oldY,
     fun same => p.ne (Singletons.packet_inj same), p.only_packets⟩

def NativeExit : Prop :=
  ∀ {k : Nat} {v : Agent → Fin (k+3) → ℝ}
    {X Y : Agent → Finset (Fin (k+3))}, AllInventory.Positive v →
      (∀ i, AllInventory.DistinctRow (v i)) →
      AllInventory.ExhaustivePair v X Y →
      (∀ i, 2≤(X i).card) → (∀ i, 2≤(Y i).card) → False

theorem nonbare_of_native (exit : NativeExit) : NonbareExit := by
  intro k v p x y
  exact exit p.positive p.generic (physical_exhaustive p) x y

theorem exact_of_native (exit : NativeExit) (G : Type) [Fintype G] [DecidableEq G]
    (large : 4 ≤ Fintype.card G) : IsLeast (allCounts Agent G) 3 :=
  exact_of_nonbare (nonbare_of_native exit) G large

end AllocationTheory.MinimumTransfer
