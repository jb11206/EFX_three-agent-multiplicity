import MinimumMultiplicity.ExteriorGeometry.MixedLarge
import MinimumMultiplicity.AllocationTheory.ReceiptTicketCore
import MinimumMultiplicity.AllocationTheory.RigidLeaf

namespace AllocationTheory.AllInventory.MixedOne
open Finset
variable {k:Nat}
local notation "G" => Fin (k+3)
local notation "V" => Agent→G→ℝ
local notation "B" => Agent→Finset G

theorem smaller_own_heads (v:V) {b:Agent→ℝ} {Z W:B} (c:QuotePair v b Z W)
    (i:Agent) (S:Finset G) (x:G) (xn:x∉S) (big:Z i=insert x S) (small:W i=S)
    (att:FloorAlternate v i W (b i)) : MaxPhysicalHead (v i) (Z i) (val (v i) S) := by
  obtain ⟨j,_,_,budget,_⟩:=att
  rw [small] at budget
  have head:(Z i).erase x=S:=by rw [big,erase_insert xn]
  refine ⟨⟨x,big ▸ mem_insert_self _ _,congrArg (val (v i)) head⟩,?_⟩
  intro t tm
  by_cases tx:t=x
  · rw [tx,head]
  · have ne:(Z i).erase t≠W i:=by
      intro eq; apply xn;rw [←small,←eq]
      exact mem_erase.mpr ⟨Ne.symm tx,big ▸ mem_insert_self _ _⟩
    exact (fresh_own_head_below_row_potential v c.pos i Z W c.fullX c.fairX (c.max _) t tm ne c.exclusive).trans budget

theorem wider_rigid_of_smaller (v:V) {b:Agent→ℝ} {Z W:B} (c:QuotePair v b Z W)
    (i j o:Agent) (ij:i≠j) (io:i≠o) (jo:j≠o) (S T K:Finset G) (x:G)
    (xs:x∉S) (xt:x∉T) (st:S≠T)
    (zi:Z i=insert x S) (wi:W i=S) (zo:Z o=T) (wo:W o=insert x T) (zj:Z j=K)
    (att:FloorAlternate v i W (b i)) (no:¬FloorAlternate v i Z (b i)) :
    RigidOn v i Z ∧ val (v i) K<val (v i) S ∧ MaxPhysicalHead (v i) (Z i) (val (v i) S) := by
  have heads:=smaller_own_heads v c i S x xs zi wi att
  have pay:=c.fairY i o x (wo ▸ mem_insert_self _ _)
  rw [wo,wi,erase_insert xt] at pay
  have more:val (v i) T<val (v i) S:=lt_of_le_of_ne pay (fun h=>st ((c.gen i h).symm))
  have sub:val (v i) S≤val (v i) (Z i):=by
    rw [zi]; apply val_mono _ (fun g=>(c.pos i g).le); exact subset_insert ..
  have head:(Z i).erase x=S:=by rw [zi,erase_insert xs]
  have budget:b i≤val (v i) S:=by obtain ⟨_,_,_,z,_⟩:=att;rwa [wi] at z
  have below:val (v i) K<val (v i) S:=by
    by_contra! bank
    apply no
    refine ⟨j,Ne.symm ij,?_,budget.trans sub,zj ▸ budget.trans bank⟩
    intro l g member
    have lab:∀i j o l:Agent,i≠j→i≠o→j≠o→l=i ∨ l=j ∨ l=o:=by decide
    rcases lab i j o l ij io jo with a|a|a <;> subst l
    · rw [zj];exact ((heads.2 _ member).trans bank)
    · exact val_erase_le _ (fun z=>(c.pos i z).le) _ _ member
    · rw [zj,zo] at *;exact ((val_erase_le _ (fun z=>(c.pos i z).le) _ _ member).trans more.le).trans bank
  refine ⟨?_,below,heads⟩
  intro q qn accept
  have h:=accept i x (zi ▸ mem_insert_self _ _);rw [head] at h
  have lab:∀i j o q:Agent,i≠j→i≠o→j≠o→q≠i→q=j ∨ q=o:=by decide
  rcases lab i j o q ij io jo qn with hq|hq
  · subst q;rw [zj] at h;exact below.not_ge h
  · subst q;rw [zo] at h;exact more.not_ge h

end AllocationTheory.AllInventory.MixedOne
