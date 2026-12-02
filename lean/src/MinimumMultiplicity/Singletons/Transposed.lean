import MinimumMultiplicity.Singletons.Permuted
import MinimumMultiplicity.Singletons.ScalarCutter
namespace AllocationTheory.Singletons
open Finset ValuationTools.FiniteRepricing
open AllocationTheory.AllInventory (Agent val reorder Accepts)
variable {n:Nat}
local notation "A" => Agent
local notation "G" => Fin (n+4)
local notation "Market" => (A→G→ℝ)
local notation "Owner" => (G→A)
namespace Transposed

private theorem matching : ∀ a b c i t:A,a≠b→a≠c→b≠c→i≠c→t≠c→
    ∃ q:A→A,Function.Bijective q ∧ q i=c ∧ q c=t ∧
       ∀k, k=c ∨ k=i ∨ q k=k ∨ q k=Equiv.swap a b k := by decide
private theorem v_swap : ∀ r:A→A,Function.Bijective r → ∀ a, r a≠a → (∃ i,r i=i) →
    ∃ b c:A,a≠b ∧ a≠c ∧ b≠c ∧ ∀j,r j=Equiv.swap a b j := by decide

theorem move_exit {v:Market} (p:Pair v) (m:Marks p) (a b c:A)
    (ab:a≠b) (ac:a≠c) (bc:b≠c) {h:G} (hx:packet p.X a={h})
    (T:∀i,packet p.Y i=packet p.X (Equiv.swap a b i)):False:=by
  let r:=Equiv.swap a b
  have ra:r a=b:=Equiv.swap_apply_left ..;have rb:r b=a:=Equiv.swap_apply_right ..
  have rc:r c=c:=Equiv.swap_apply_of_ne_of_ne ac.symm bc.symm
  have eq:packet p.Y=reorder (packet p.X) r:=funext T
  have ex:=packet_efx (fun i g=>(p.positive i g).le) p.oldX
  have ey:=packet_efx (fun i g=>(p.positive i g).le) p.oldY
  have alt (i:A):Accepts v i (packet p.X) (r i):=
    (AllInventory.accepts_reorder v i _ r i).mp (eq ▸ ey i)
  have grant (i:A):∃j,j≠i ∧ Accepts v i (packet p.X) j ∧
    (m.floor i≤val (v i) (packet p.X i) ∨ m.floor i≤val (v i) (packet p.X (r i))):=by
    obtain gr:=m.grant i;obtain own:=m.own i
    cases s:m.side i
    · rw [s] at gr own;exact ⟨m.other i,m.away i,gr,Or.inl own⟩
    · rw [s] at gr own
      change Accepts v i (packet p.Y) (m.other i) at gr
      have g:Accepts v i (packet p.X) (r (m.other i)):=
        (AllInventory.accepts_reorder v i _ r _).mp (eq ▸ gr)
      by_cases ji:r (m.other i)=i
      · exact ⟨r i,fun e=>m.away i (r.injective (ji.trans e.symm)),alt i,
          Or.inr (by simpa only [Pair.board,ite_true,T] using own)⟩
      · exact ⟨_,ji,g,Or.inr (by simpa only [Pair.board,ite_true,T] using own)⟩
  have inj:=packet_separates _ p.surjX
  obtain ⟨t,tc,gt,_⟩:=grant c
  have veto (i:A)(ic:i≠c):¬Accepts v i (packet p.X) c:=by
    intro icpaid
    obtain ⟨q,bij,qi,qc,opts⟩:=matching a b c i t ab ac bc ic tc
    let e:=Equiv.ofBijective q bij
    have bill (k:A):Accepts v k (packet p.X) (e k):=by
      change Accepts v k (packet p.X) (q k)
      rcases opts k with ca|ia|own|other
      · subst k;simpa only [qc] using gt
      · subst k;simpa only [qi] using icpaid
      · rw [own];exact ex k
      · simpa only [other] using alt k
    rcases p.only_packets _ (AllInventory.full_reorder _ (packet_full p.X) e)
        (AllInventory.fair_reordered v _ e bill) with x|y
    · exact ic (by simpa only [e,reorder,Equiv.ofBijective_apply,qi] using (inj (congrFun x i)).symm)
    · have aeq: e c=r c:=inj ((congrFun y c).trans (T c))
      exact tc (qc.symm.trans (aeq.trans rc))
  have cheap:val (v a) (packet p.X c) ≤ v a h:=by
    by_contra! no
    apply veto a ac;intro j x xm
    apply (ex a j x xm).trans
    simpa [hx,AllInventory.val] using no.le
  have floor:m.floor a≤v a h:=by
    cases s:m.side a
    · have low:=m.own a;rw [s] at low;simpa [Pair.board,hx,AllInventory.val] using low
    · have gr:=m.grant a;rw [s] at gr
      change Accepts v a (packet p.Y) (m.other a) at gr
      have g:Accepts v a (packet p.X) (r (m.other a)):=
        (AllInventory.accepts_reorder v a _ r _).mp (eq ▸ gr)
      have ob:m.other a=b:=by
        rcases Shifted.trio a b c ab ac bc (m.other a) with W|W|W
        · exact (m.away a W).elim
        · exact W
        · rw [W,rc] at g;exact (veto a ac g).elim
      have low:=m.alt a;rw [s] at low
      change m.floor a≤val (v a) (packet p.Y (m.other a)) at low
      rw [ob,T,Equiv.swap_apply_right,hx] at low;simpa [AllInventory.val] using low
  have peak:∃x∈packet p.X b,val (v b) (packet p.X c)<val (v b) ((packet p.X b).erase x):=by
    by_contra! no
    apply veto b bc;intro j g gm
    rcases Shifted.trio a b c ab ac bc j with ja|jb|jc
    · subst j;rw [hx] at gm ⊢;obtain rfl:=mem_singleton.mp gm
      simpa [AllInventory.val] using AllInventory.val_nonneg (v b) (fun g=>(p.positive b g).le) (packet p.X c)
    · subst j;exact no g gm
    · subst j;exact AllInventory.val_erase_le _ (fun g=>(p.positive b g).le) _ _ gm
  have gone:packet p.Y a≠{h}:=by
    rw [T,Equiv.swap_apply_left];exact fun e=>ab (inj (hx.trans e.symm))
  let C:LiteralBank.Cutter p m a c b h:=⟨ac,ab,bc.symm,hx,gone,floor,cheap,peak,fun _ i=>⟨_,T i⟩⟩
  exact C.scalar_exit

theorem same_exit {v:Market} (p:Pair v) {a:A} {h:G} (hx:packet p.X a={h}) (same:Same p):False:=by
  obtain ⟨r,rr⟩:=same
  have T:∀i,packet p.Y i=packet p.X (r.symm i):=fun i=>by simpa using (rr (r.symm i)).symm
  by_cases gone:packet p.Y a={h}
  · exact fixed_bare_incompatible p hx gone
  obtain ⟨m⟩:=genuine_marks p hx gone
  by_cases move:∀i,r.symm i≠i
  · exact Cycled.bare_three_cycle p m r.symm move T hx
  push_neg at move
  have ma:r.symm a≠a:=fun W=>gone ((T a).trans (by rw [W];exact hx))
  obtain ⟨b,c,ab,ac,bc,eq⟩:=v_swap r.symm r.symm.bijective a ma move
  exact move_exit p m a b c ab ac bc hx (fun i=>(T i).trans (congrArg (packet p.X) (eq i)))
end Transposed
end AllocationTheory.Singletons
