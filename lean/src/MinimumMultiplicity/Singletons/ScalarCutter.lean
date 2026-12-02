import MinimumMultiplicity.Singletons.TrueMarks
namespace AllocationTheory.Singletons
open Finset ValuationTools.FiniteRepricing
open AllocationTheory.AllInventory (Agent val reorder Accepts)
variable {n:Nat}
local notation "A" => Agent
local notation "G" => Fin (n+4)
local notation "Market" => (A→G→ℝ)
local notation "Owner" => (G→A)
local notation "Board" => (A→Finset G)

namespace LiteralBank
open AllocationTheory.CrossingScalar (Pays)
structure Cutter {v:Market} (p:Pair v) (m:Marks p) (a b k:A) (h:G) : Prop where
  ab:a≠b
  ak:a≠k
  bk:b≠k
  bare:packet p.X a={h}
  gone:packet p.Y a≠{h}
  upper:m.floor a≤v a h
  cheap:val (v a) (packet p.X b)≤v a h
  veto:∃x∈packet p.X k,val (v k) (packet p.X b)<val (v k) ((packet p.X k).erase x)
  reflected:(∃j,packet p.Y j={h}) → ∀i,∃j,packet p.Y i=packet p.X j
namespace Cutter
variable {v:Agent→Fin (n+4)→ℝ} {p:@Pair n v} {m:Marks p} {a b k:Agent} {h:Fin (n+4)}
theorem lift_one (C:Cutter p m a b k h) {D E:Finset G} (cut:FloorTrim.Cut univ {h} D E)
    {j:A} (ja:j≠a) (gp:Pays (v j) E {h}) (gd:Pays (v j) E D)
    (noLarge:¬packet p.X k⊂D) : Pays (v a) {h} D := by
  let e:=Equiv.swap (0:A) a;let u:=AllInventory.rowPrice e v
  have ea:e 0=a:=Equiv.swap_apply_left ..
  let X:=reorder (packet p.X) e;let Y:=reorder (packet p.Y) e
  have xa:X 0={h} := by change packet p.X (e 0)={h};rw [ea,C.bare]
  have J:e.symm j≠0:=fun eq=>ja ((e.apply_symm_apply j).symm.trans ((congrArg e eq).trans ea))
  have seen:BareSpecial.Cuts.Seen X Y {h} := ⟨X,Or.inl rfl,0,xa⟩
  have ub:m.floor a≤val (u 0) {h}:=by simpa [u,AllInventory.rowPrice,ea,AllInventory.val] using C.upper
  have oldsmall (l:A) (sub:packet p.X l⊂D) : val (u 0) (packet p.X l)≤val (u 0) {h} := by
    rcases Shifted.trio a b k C.ab C.ak C.bk l with qa|qb|qk
    · rw [qa,C.bare]
    · rw [qb];simpa [u,AllInventory.rowPrice,ea,AllInventory.val] using C.cheap
    · exact (noLarge (qk ▸ sub)).elim
  have small : ∀T,T⊂D→BareSpecial.Cuts.Link X Y {h} T→val (u 0) T≤val (u 0) {h} := by
    rintro T sub ⟨Z,z,⟨t,th⟩,⟨l,lt⟩,_⟩
    rcases z with rfl|rfl
    · change packet p.X (e l)=T at lt;rw [←lt] at sub ⊢;exact oldsmall _ sub
    · obtain ⟨j,eq⟩:=C.reflected ⟨e t,th⟩ (e l)
      change packet p.Y (e l)=T at lt;rw [eq] at lt;rw [←lt] at sub ⊢;exact oldsmall j sub
  have cap:=BareSpecial.Cuts.paid_unless_compatible u (fun i g=>p.positive (e i) g) (m.actual a) X Y
    (BareSpecial.catalogue_names v _ _ p.only_packets e) {h} D E seen cut ub (e.symm j) J
    (by simpa [u,AllInventory.rowPrice] using gp) (by simpa [u,AllInventory.rowPrice] using gd) small
  simpa [u,AllInventory.rowPrice,ea] using cap
theorem old_split (C:Cutter p m a b k h) : FloorTrim.Cut univ {h} (packet p.X b) (packet p.X k) := by
  let D:=packet p.X b;let E:=packet p.X k
  have fld:=packet_full p.X
  refine ⟨C.bare ▸ AllInventory.full_disjoint _ fld C.ab,C.bare ▸ AllInventory.full_disjoint _ fld C.ak,
     AllInventory.full_disjoint _ fld C.bk,?_⟩
  apply eq_univ_of_forall;intro g
  rcases Shifted.trio a b k C.ab C.ak C.bk (p.X g) with ga|gb|gc
  · exact mem_union_left _ (mem_union_left _ (C.bare ▸ (Shifted.memP ..).mpr ga))
  · exact mem_union_left _ (mem_union_right _ ((Shifted.memP ..).mpr gb))
  · exact mem_union_right _ ((Shifted.memP ..).mpr gc)

private theorem fullmem {F P Q:Finset G} (c:FloorTrim.Cut univ F P Q) (g:G) : g∈F ∨g∈P∨g∈Q := by
  simpa only [mem_union,or_assoc] using (c.full ▸ mem_univ g : g∈F∪P∪Q)
private theorem invert {F P Q:Finset G} (c:FloorTrim.Cut univ F P Q) : FloorTrim.Cut univ F Q P :=
  ⟨c.fe,c.fd,c.de.symm,by simpa only [union_assoc,union_comm Q P] using c.full⟩

theorem avoids (C:Cutter p m a b k h) {D E:Finset G}
    (cut:FloorTrim.Cut univ {h} D E) (pay:Pays (v k) E D) :
    ¬packet p.X k⊆D := by
  intro sub
  have old:=C.old_split
  have inP:E⊆packet p.X b := by
    intro g gm
    rcases fullmem old g with gh|gb|gk
    · exact (disjoint_left.mp cut.fe gh gm).elim
    · exact gb
    · exact (disjoint_left.mp cut.de (sub gk) gm).elim
  have vE:=AllInventory.val_mono _ (fun g=>(p.positive k g).le) inP
  obtain ⟨x,xm,more⟩:=C.veto
  have dmem:=sub xm
  have exposed:=AllInventory.val_mono _ (fun g=>(p.positive k g).le) (erase_subset_erase x sub)
  exact more.not_ge ((exposed.trans (pay x dmem)).trans vE)

private theorem from_split (C:Cutter p m a b k h)
    {D E:Finset G} (cut:FloorTrim.Cut univ {h} D E) (B:Pays (v b) D E) (L:Pays (v k) D E) (R:Pays (v k) E D) : False := by
  let W:Owner:=fun g=>if g=h then a else if g∈D then b else k
  have dh:h∉D:=by simpa using cut.fd
  have eh:h∉E:=by simpa using cut.fe
  have owned : ∀g:G,W g=a ↔ g=h := by
    intro g;by_cases gh:g=h <;> by_cases gd:g∈D <;> simp [W,gh,gd,Ne.symm C.ab,Ne.symm C.ak]
  have ownedB : ∀g:G,W g=b ↔ g∈D := by
    intro g;by_cases gh:g=h <;> by_cases gd:g∈D <;> simp_all [W,C.ab,Ne.symm C.bk]
  have wa:packet W a={h} := by ext g;simpa only [Shifted.memP,mem_singleton] using owned g
  have wb:packet W b=D := by ext g;simpa only [Shifted.memP] using ownedB g
  have wk:packet W k=E := by
    ext g;rw [Shifted.memP]
    rcases fullmem cut g with gh|gd|ge
    · obtain rfl:=mem_singleton.mp gh;simp [W,eh,C.ak]
    · have gh:g≠h:=fun e=>dh (e ▸ gd)
      have ne:g∉E := fun q=>disjoint_left.mp cut.de gd q
      simp [W,gd,ne,gh,C.bk]
    · have gh:g≠h:=fun e=>eh (e ▸ ge)
      have no:g∉D := fun q=>disjoint_left.mp cut.de q ge
      simp [W,ge,no,gh]
  have nn:Nonnegative v:=fun i g=>(p.positive i g).le
  have barePays (i:A) (T:Finset G) : Pays (v i) T {h} := by
    intro g gm;obtain rfl:=mem_singleton.mp gm;simpa [CrossingScalar.cash,AllInventory.val] using AllInventory.val_nonneg (v i) (nn i) T
  have nd:=C.avoids cut R
  have ne:=C.avoids (invert cut) L
  have aD:=C.lift_one cut (Ne.symm C.ak) (barePays k E) R (fun t=>nd t.subset)
  have aE:=C.lift_one (invert cut) (Ne.symm C.ab) (barePays b D) B (fun t=>ne t.subset)
  have fair:AllInventory.EFX v (packet W) := by
    intro i j g gm;by_cases same:i=j
    · rw [←same] at gm ⊢;exact AllInventory.val_erase_le _ (nn i) _ _ gm
    rcases Shifted.trio a b k C.ab C.ak C.bk i with e|e|e <;>
      rcases Shifted.trio a b k C.ab C.ak C.bk j with q|q|q <;>
      first | exact (same (e.trans q.symm)).elim |
        simp only [e,q,wa,wb,wk] at gm ⊢ <;>
        first | exact aD g gm | exact aE g gm | exact B g gm | exact R g gm | exact barePays _ _ g gm
  rcases p.only_packets _ (packet_full W) fair with X|Y
  · exact ne (by rw [←wk,congrFun X k])
  · exact C.gone ((congrFun Y a).symm.trans wa)

theorem scalar_exit (C:Cutter p m a b k h) : False := by
  let S:Finset G:=univ\{h};let P:=packet p.X b
  have old:=C.old_split
  have sub:P⊆S:=by intro g gm;exact mem_sdiff.mpr ⟨mem_univ _,fun q=>disjoint_left.mp old.fd q gm⟩
  obtain ⟨x,xe⟩:=p.surjX b
  obtain ⟨y,ye⟩:=p.surjX k
  have ym: y∈packet p.X k := (Shifted.memP ..).mpr ye
  have pos:(S\P).Nonempty := ⟨y,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun q=>disjoint_left.mp old.fe q ym⟩,fun q=>disjoint_left.mp old.de q ym⟩⟩
  obtain ⟨D,ds,_,_,_,_,LR,RL⟩:=TwoRow.balance (v k) (fun g=>(p.positive k g).le) S P sub
     ⟨x,(Shifted.memP ..).mpr xe⟩ pos
  let E:=S\D
  have cut : FloorTrim.Cut univ {h} D E := by
    refine ⟨disjoint_left.mpr (fun x xh xd=>(mem_sdiff.mp (ds xd)).2 xh),
      disjoint_left.mpr (fun x xh xe=>(mem_sdiff.mp (mem_sdiff.mp xe).1).2 xh),
      disjoint_left.mpr (fun x xd xe=>(mem_sdiff.mp xe).2 xd),?_⟩
    apply eq_univ_of_forall;intro g
    by_cases gh:g=h
    · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr gh))
    by_cases gd:g∈D
    · exact mem_union_left _ (mem_union_right _ gd)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,by simpa using gh⟩,gd⟩)
  rcases le_total (val (v b) E) (val (v b) D) with best|best
  · exact from_split C cut (fun g gm=>(AllInventory.val_erase_le _ (fun g=>(p.positive b g).le) g E gm).trans best) LR RL
  · exact from_split C (invert cut) (fun g gm=>(AllInventory.val_erase_le _ (fun g=>(p.positive b g).le) g D gm).trans best) RL LR
end Cutter

end LiteralBank
end AllocationTheory.Singletons
