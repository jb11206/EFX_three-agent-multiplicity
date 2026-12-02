import MinimumMultiplicity.AllocationTheory.ChartTicketCore
import MinimumMultiplicity.AllocationTheory.ChartStationaryOrigins

namespace AllocationTheory.AllInventory.MixedOne
open Finset
variable {k:Nat}
local notation "G" => Fin (k+3)
local notation "V" => Agent→G→ℝ
local notation "B" => Agent→Finset G

private theorem swap_at_stationary (v:V) {b:Agent→ℝ} {X Y:B} (c:QuotePair v b X Y)
    (Z:B) (full:Full Z) (fair:EFX v Z) (j:Agent) (jn:j≠0)
    (freshX:Z j≠X 0) (freshY:Z j≠Y 0) (accept:Accepts v j Z 0)
    (start:Accepts v 0 Z j ∨ b 0<val (v 0) (Z j)) : False := by
  let r:=Equiv.swap (0:Agent) j
  let W:=reorder Z r
  have r0:r 0=j:=Equiv.swap_apply_left ..
  have rj:r j=0:=Equiv.swap_apply_right ..
  have np:W≠X:=fun e=>freshX (r0 ▸ congrFun e 0)
  have nq:W≠Y:=fun e=>freshY (r0 ▸ congrFun e 0)
  have other (i:Agent) (ne:i≠0):Accepts v i W i:=by
    apply (accepts_reorder ..).mpr
    by_cases h:i=j
    · subst i;rw [rj];exact accept
    · rw [show r i=i from Equiv.swap_apply_of_ne_of_ne ne h];exact fair i
  rcases start with ac|high
  · apply no_complete_other v c W (full_reorder _ full r) np nq
    intro i
    by_cases h:i=0
    · subst i;apply (accepts_reorder ..).mpr;rw [r0];exact ac
    · exact other i h
  · apply no_strict_bank_other v c 0 W (full_reorder _ full r) np nq _ other
    change b 0<val (v 0) (Z (r 0));rwa [r0]

def X (K P Q:Finset G) (x:G) : B := ![K,insert x P,Q]
def Y (K P Q:Finset G) (x:G) : B := ![K,P,insert x Q]

theorem larger_attainers (v:V) {b:Agent→ℝ} (K P Q:Finset G) (x:G)
    (xp:x∉P) (xq:x∉Q) (xk:x∉K) (pq:P≠Q)
    (c:QuotePair v b (X K P Q x) (Y K P Q x))
    (maxB:FloorAlternate v 1 (X K P Q x) (b 1))
    (maxC:FloorAlternate v 2 (Y K P Q x) (b 2)) : False := by
  let XX:=X K P Q x; let YY:=Y K P Q x
  have px:(insert x P).erase x=P:=erase_insert xp
  have qx:(insert x Q).erase x=Q:=erase_insert xq
  have bg:val (v 1) Q<val (v 1) P:=by
    have pay:=c.fairY 1 2 x (mem_insert_self ..)
    change val (v 1) ((insert x Q).erase x)≤val (v 1) P at pay;rw [qx] at pay
    exact lt_of_le_of_ne pay (fun h=>pq ((c.gen 1 h).symm))
  have cg:val (v 2) P<val (v 2) Q:=by
    have pay:=c.fairX 2 1 x (mem_insert_self ..)
    change val (v 2) ((insert x P).erase x)≤val (v 2) Q at pay;rw [px] at pay
    exact lt_of_le_of_ne pay (fun h=>pq (c.gen 2 h))
  have gb:Accepts v 1 XX 0:=by
    obtain ⟨j,ji,ok,_⟩:=maxB
    fin_cases j
    · exact ok
    · contradiction
    · have h:=ok 1 x (mem_insert_self ..)
      change val (v 1) ((insert x P).erase x)≤val (v 1) Q at h; rw [px] at h;exact (bg.not_ge h).elim
  have gc:Accepts v 2 YY 0:=by
    obtain ⟨j,ji,ok,_⟩:=maxC
    fin_cases j
    · exact ok
    · have h:=ok 2 x (mem_insert_self ..)
      change val (v 2) ((insert x Q).erase x)≤val (v 2) P at h; rw [qx] at h;exact (cg.not_ge h).elim
    · contradiction
  have notK (R:Finset G):insert x R≠K := fun e=>xk (e ▸ mem_insert_self x R)
  have grow (R:Finset G) (nh:x∉R) : val (v 0) R<val (v 0) (insert x R):=by
    simp only [val,Finset.sum_insert nh];linarith [c.pos 0 x]
  rcases c.matched 0 with ⟨j,ji,ac,_,fee⟩|⟨j,ji,ac,_,fee⟩
  · fin_cases j
    · contradiction
    · exact swap_at_stationary v c XX c.fullX c.fairX 1 (by decide) (notK P) (notK P) gb (Or.inl ac)
    · exact swap_at_stationary v c YY c.fullY c.fairY 2 (by decide) (notK Q) (notK Q) gc (Or.inr (fee.trans_lt (grow Q xq)))
  · fin_cases j
    · contradiction
    · exact swap_at_stationary v c XX c.fullX c.fairX 1 (by decide) (notK P) (notK P) gb (Or.inr (fee.trans_lt (grow P xp)))
    · exact swap_at_stationary v c YY c.fullY c.fairY 2 (by decide) (notK Q) (notK Q) gc (Or.inl ac)

end AllocationTheory.AllInventory.MixedOne
