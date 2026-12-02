import MinimumMultiplicity.Singletons.SingletonCriteria
import MinimumMultiplicity.AllocationTheory.NoCommon.SingleOutsiderVeto

namespace AllocationTheory.BareSpecial
open Finset AllocationTheory.AllInventory
open AllocationTheory.AllInventory (val)
variable {k:Nat}
local notation "G" => Fin (k+3)
local notation "V" => Agent→G→ℝ
local notation "B" => Agent→Finset G
theorem two_high_excluded (v : V) (pos : Positive v) {b : ℝ} (M : MaximalPotential v b)
    (U W T : Finset G) (f : Full (![U,W,T] : B)) (i : Agent) (oi : i≠0)
    (acc : Accepts v i ![U,W,T] 2) : ¬(b<val (v 0) U ∧ b<val (v 0) W) := by
  have ext : i=1 ∨ i=2 := by fin_cases i <;> first | exact False.elim (oi rfl) | decide
  rintro ⟨hu,hw⟩
  rcases strict_potential_cap v pos M U W T f i ext acc with a|a
  · exact (not_le_of_gt hu) a
  · exact (not_le_of_gt hw) a

structure Stock (v : V) (X : B) : Prop where
  adm : Admissible v X
  ordered : val (v 0) (X 0)<val (v 0) (X 1)
  maximal : ∀ Y, Admissible v Y → potential v Y ≤ potential v X
  fail : ¬MatchingPattern (fun i j => Accepts v i X j)

theorem Stock.floor {v : V} {X : B} (s : Stock v X) :
    MaximalPotential v (val (v 0) (X 0)) := by
  have eq : potential v X=val (v 0) (X 0) := min_eq_left s.ordered.le
  exact ⟨X,s.adm,eq.symm,fun Y a => (s.maximal Y a).trans_eq eq⟩

theorem Stock.middle {v : V} {X : B} (s : Stock v X) (pos : Positive v) :
    TwoWith v (X 1) := by
  obtain ⟨g,t,dg,dt⟩ := terminal_data v pos X s.adm s.ordered s.maximal s.fail
  exact two_in_terminal_middle v pos X s.adm s.ordered s.maximal dg dt

theorem Stock.mixed {v : V} {X : B} (s : Stock v X) (pos : Positive v)
    {i : Agent} (hi : i≠0) {g : G} (d : TerminalData v X i g) :
    ∃ p∈X 0, val (v i) ((X 2).erase g) < val (v i) (insert g ((X 0).erase p)) := by
  classical
  have gP : g∉X 0 := fun h => (by decide : (0:Agent)≠2) (full_owner_unique X s.adm.1 h d.mem)
  let Y : B := ![insert g (X 0), X 1, (X 2).erase g]
  have fy : Full Y := by
    have m := movePacket_partition univ X s.adm.1 0 2 (by decide) g d.mem
    have eq : movePacket X 0 2 g = Y := by funext a; fin_cases a <;> rfl
    rwa [eq] at m
  have cap := two_high_excluded v pos s.floor (insert g (X 0)) (X 1) ((X 2).erase g) fy i hi
  have no : ¬Accepts v i Y 2 := by
    intro a
    apply cap a
    refine ⟨?_,s.ordered⟩
    rw [val_insert _ _ _ gP]; linarith [pos 0 g]
  by_contra! deny
  apply no
  intro j x mem
  fin_cases j
  · change x∈insert g (X 0) at mem
    change val (v i) ((insert g (X 0)).erase x) ≤ val (v i) ((X 2).erase g)
    rcases mem_insert.mp mem with rfl | old
    · simpa [gP] using d.overP.le
    · have ne : x≠g := fun h => gP (h ▸ old)
      rw [erase_insert_of_ne ne.symm]
      exact deny x old
  · exact (val_erase_le (v i) (fun x => (pos i x).le) _ _ mem).trans d.overQ.le
  · exact val_erase_le (v i) (fun x => (pos i x).le) _ _ mem

private theorem row_cases : ∀ i j t:Agent,i≠j→i≠t→j≠t→∀a,a=i ∨ a=j ∨ a=t := by decide
private theorem other (a b:Agent):∃ c:Agent,c≠a ∧ c≠b :=
  (by decide : ∀a b:Agent,∃c,c≠a ∧ c≠b) a b

private theorem covers {X:B} (full:Full X) (i j c:Agent) (ij:i≠j) (ic:i≠c) (jc:j≠c)
    (g:G):g∈X i∨g∈X j∨g∈X c:=by
  obtain ⟨t,mt,_⟩:=full.2 g (mem_univ g)
  rcases row_cases i j c ij ic jc t with rfl|rfl|rfl
  · exact Or.inl mt
  · exact Or.inr (Or.inl mt)
  · exact Or.inr (Or.inr mt)

theorem ExhaustivePair.stationary_matches {v:V} {X Y:B} (c:ExhaustivePair v X Y)
    (pos:Positive v) (fixed:X 0=Y 0) {i:Agent} (i0:i≠0) {h:G} (bare:X i={h})
    {W:B} (s:Stock v W):False:=by
  classical
  obtain ⟨L,T,fl,el,ft,et,lm,tm,lt⟩:=s.middle pos
  have mid:W 1=X 0:=by
    rcases c.exhaust L fl el with e|e
    · exact lm.symm.trans (congrFun e 0)
    · exact (lm.symm.trans (congrFun e 0)).trans fixed.symm
  obtain ⟨j,j0,ji⟩:=other 0 i
  have outside:W 0∪W 2=insert h (X j):=by
    ext g
    simp only [mem_union,mem_insert]
    constructor
    · intro ww
      have nmid:g∉W 1:=by
        intro gm;rcases ww with u|u
        · exact (by decide : (0:Agent)≠1) (full_owner_unique _ s.adm.1 u gm)
        · exact (by decide : (2:Agent)≠1) (full_owner_unique _ s.adm.1 u gm)
      rcases covers c.fullX 0 i j i0.symm j0.symm ji.symm g with bad|one|ok
      · exact (nmid (mid.symm ▸ bad)).elim
      · exact Or.inl (mem_singleton.mp (bare ▸ one))
      · exact Or.inr ok
    · intro xx
      have nX:g∉X 0:=by
        intro gm;rcases xx with eq|u
        · have u:g∈X i:=bare.symm ▸ mem_singleton.mpr eq
          exact i0 (full_owner_unique _ c.fullX u gm)
        · exact j0 (full_owner_unique _ c.fullX u gm)
      rcases covers s.adm.1 0 1 2 (by decide) (by decide) (by decide) g with u|m|u
      · exact Or.inl u
      · exact (nX (mid ▸ m)).elim
      · exact Or.inr u
  obtain ⟨b,t,Bd,Td⟩:=terminal_data v pos W s.adm s.ordered s.maximal s.fail
  have choose:∃ x,TerminalData v W i x:=by
    fin_cases i
    · exact (i0 rfl).elim
    · exact ⟨_,Bd⟩
    · exact ⟨_,Td⟩
  obtain ⟨x,term⟩:=choose
  obtain ⟨p,pm,mix⟩:=s.mixed pos i0 term
  apply EFX.SingleOutsider.single_outsider_veto (v i) (fun g=>(pos i g).le) h
    (W 0) (W 2) (X j) (full_disjoint _ s.adm.1 (by decide)) outside _ x term.mem term.least term.overP p pm mix
  intro g gm;have ok:=c.fairX i j g gm;simpa only [bare,AllInventory.val,EFX.SingleOutsider.price,Finset.sum_singleton] using ok

theorem ExhaustivePair.marked_zero_of_stationary_outsider {v:V} {X Y:B}
    (c:ExhaustivePair v X Y) (pos:Positive v) (gen:DistinctRow (v 0))
    (fixed:X 0=Y 0) {i:Agent} (i0:i≠0) {h:G} (bare:X i={h}):
    ∃ b,MaximalPotential v b ∧ (AttainsQuote v 0 X b ∨ AttainsQuote v 0 Y b):=by
  obtain ⟨W,ad,_,xy,high⟩:=maximal_admissible_ordered v pos gen
  have mx:MaximalPotential v (potential v W):=⟨W,ad,rfl,high⟩
  have matching:MatchingPattern (fun i j=>Accepts v i W j):=by
    by_contra fail;exact c.stationary_matches pos fixed i0 bare ⟨ad,xy,high,fail⟩
  obtain ⟨U,full,fair,ticket⟩:=matched_at_potential v W ad matching
  have paid:=floor_alt_attains v mx U full fair ticket
  refine ⟨_,mx,?_⟩
  rcases c.exhaust U full fair with e|e
  · exact Or.inl (e ▸ paid)
  · exact Or.inr (e ▸ paid)

theorem ExhaustivePair.mark_all_from_moving_bare {v:V} {X Y:B}
    (c:ExhaustivePair v X Y) (pos:Positive v) (gen:∀i,DistinctRow (v i))
    {i:Agent} {h:G} (bare:X i={h}) (gone:X i≠Y i) (j:Agent):
    ∃ b,MaximalPotential (rowPrice (Equiv.swap 0 j) v) b ∧
      (AttainsQuote v j X b ∨ AttainsQuote v j Y b):=by
  by_cases same:X j=Y j
  · let r:=Equiv.swap (0:Agent) j
    have r0:r 0=j:=Equiv.swap_apply_left ..
    have ij:i≠j:=fun eq=>gone (eq.symm ▸ same)
    have nz:r.symm i≠0:=fun eq=>ij ((r.apply_symm_apply i).symm.trans ((congrArg r eq).trans r0))
    have bx:reorder X r (r.symm i)={h}:=by simpa only [reorder,Equiv.apply_symm_apply] using bare
    have keep:reorder X r 0=reorder Y r 0:=by simpa only [reorder,r0] using same
    obtain ⟨b,m,paid⟩:=(c.relabel r).marked_zero_of_stationary_outsider (fun t=>pos (r t))
      (gen (r 0)) keep nz bx
    exact ⟨b,m,paid.imp (attains_relabel_iff v j X b r r0).mp (attains_relabel_iff v j Y b r r0).mp⟩
  · exact c.attaining_at_row pos gen j same
end AllocationTheory.BareSpecial
