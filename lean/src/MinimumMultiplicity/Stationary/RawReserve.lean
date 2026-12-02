import MinimumMultiplicity.Stationary.TerminalReserve
import MinimumMultiplicity.AllocationTheory.Unmatched.CrossRow

namespace AllocationTheory.AllInventory.Unmatched
open Finset ValuationTools.FiniteRepricing
variable {k:Nat}
local notation "G" => Fin (k+3)
local notation "Price" => Agent → G → ℝ
local notation "Bills" => Agent → Finset G

private theorem cut_bank {X:Bills} (full:Full X) {F:Finset G} (sub:F⊆X 0∪X 1):
    FloorTrim.Cut univ F ((X 0∪X 1)\F) (X 2):=by
  have ar:Disjoint (X 0∪X 1) (X 2):=disjoint_union_left.mpr
    ⟨full_disjoint X full (show (0:Agent)≠2 by decide),full_disjoint X full (show (1:Agent)≠2 by decide)⟩
  refine ⟨disjoint_left.mpr (fun x hx m=>(mem_sdiff.mp m).2 hx),ar.mono_left sub, ar.mono_left sdiff_subset,?_⟩
  rw[union_sdiff_of_subset sub];ext g;simpa only [mem_union,mem_univ,iff_true,or_assoc] using full_cover X full g

private theorem positive_erasure {v:Price} {X:Bills} (pos:Positive v) {i:Agent} {g:G} (d:TerminalData v X i g):
    ((X 2).erase g).Nonempty:=by
  have h:0<val (v i) ((X 2).erase g):=(val_nonneg _ (fun x=>(pos i x).le) _).trans_lt d.overP
  by_contra! e;rw[e,val_empty] at h;exact (lt_irrefl _ h)

theorem Stock.one_reserve_cap {v:Price} {X:Bills} (s:Stock v X) (pos:Positive v)
    (few:¬3≤count v) {g1 g2:G} (d1:TerminalData v X 1 g1) (d2:TerminalData v X 2 g2)
    (F:Finset G) (sub:F⊆X 0∪X 1) (fresh:F≠X 1)
    (a:∀z∈F,val (v 1) (F.erase z)≤val (v 1) ((X 2).erase g1))
    (b:∀z∈F,val (v 2) (F.erase z)≤val (v 2) ((X 2).erase g2))
    (reserve:val (v 2) ((X 2).erase g2) ≤ v 2 g2 + val (v 2) ((X 0∪X 1)\F)):
    val (v 0) F≤val (v 0) (X 0):=by
  by_contra! high
  have cut:=cut_bank s.adm.1 sub
  have out:g2∉((X 0∪X 1)\F):=fun h=>disjoint_left.mp cut.de h d2.mem
  obtain ⟨U,V,full,fair⟩:=one_reserve_terminal v pos s.floor F ((X 0∪X 1)\F) (X 2) cut high d1.mem d2.mem
    (positive_erasure pos d1) (positive_erasure pos d2) d2.least _ _ a b le_rfl le_rfl
    (by simpa only [val_insert _ _ _ out] using reserve)
  exact fresh (s.all_middle pos few full fair)

theorem Stock.low_pivot {v:Price} {X:Bills} (s:Stock v X) (pos:Positive v)
    {i:Agent} (i0:i≠0) {g:G} (d:TerminalData v X i g)
    (low:∀z∈insert g (X 1),val (v i) ((insert g (X 1)).erase z)≤val (v i) ((X 2).erase g)):
    ∃ p∈X 0, val (v i) ((X 2).erase g)≤v i g+val (v i) ((X 0).erase p) ∧
      ∀z∈insert p (X 1),val (v i) ((insert p (X 1)).erase z)≤val (v i) ((X 2).erase g):=by
  obtain ⟨p,pm,fee⟩:=s.mixed pos i0 d
  have gp:g∉X 0:=fun m=> (by decide:(2:Agent)≠0) (full_owner_unique X s.adm.1 d.mem m)
  have gk:g∉X 1:=fun m=> (by decide:(2:Agent)≠1) (full_owner_unique X s.adm.1 d.mem m)
  have pk:p∉X 1:=fun m=> (by decide:(0:Agent)≠1) (full_owner_unique X s.adm.1 pm m)
  have ng:g∉(X 0).erase p:=fun m=>gp (mem_of_mem_erase m)
  rw[val_insert _ _ _ ng] at fee
  have cheap:v i p<v i g:=by linarith [val_erase (v i) p (X 0) pm,d.overP]
  refine ⟨p,pm,fee.le,?_⟩
  intro z zm
  rcases mem_insert.mp zm with rfl|zk
  · rw[erase_insert pk];exact d.overQ.le
  · have zg:z≠g:=fun e=>gk (e ▸ zk)
    have zp:z≠p:=fun e=>pk (e ▸ zk)
    have le:=low z (mem_insert_of_mem zk)
    rw[erase_insert_of_ne zg.symm,val_insert _ _ _ (fun e=>gk (mem_of_mem_erase e))] at le
    rw[erase_insert_of_ne zp.symm,val_insert _ _ _ (fun e=>pk (mem_of_mem_erase e))];linarith

end AllocationTheory.AllInventory.Unmatched
