import MinimumMultiplicity.AllocationTheory.UniqueDoubleBoard
namespace AllocationTheory.AllInventory
open Finset
variable {k:Nat}
local notation "G" => Fin (k+3)
local notation "Bills" => (Agent → Finset G)

def roll (P:Bills) (g:Agent→G) (r:Equiv.Perm Agent) (i:Agent) := insert (g (r i)) ((P i).erase (g i))
theorem marked_items_inj {P:Bills} (f:Full P) (g:Agent→G) (m:∀i,g i∈P i) :
    Function.Injective g := by
  intro i j e;by_contra ne
  exact disjoint_left.mp (full_disjoint P f ne) (m i) (e ▸ m j)
theorem marked_mem_iff {P:Bills} (f:Full P) (g:Agent→G) (m:∀i,g i∈P i) (i j:Agent) :
    g i∈P j ↔ i=j := by
  constructor
  · intro h;by_contra ne;exact disjoint_left.mp (full_disjoint P f ne) (m i) h
  · rintro rfl;exact m i
theorem roll_full (P:Bills) (f:Full P) (g:Agent→G) (m:∀i,g i∈P i) (r:Equiv.Perm Agent) :
    Full (roll P g r) := by
  refine ⟨fun _=>subset_univ _,?_⟩
  intro x _
  by_cases mark:∃i,g i=x
  · obtain ⟨i,rfl⟩:=mark
    refine ⟨r.symm i,mem_insert.mpr (Or.inl (congrArg g (r.apply_symm_apply i).symm)),?_⟩
    intro j h
    rcases mem_insert.mp h with e|tail
    · exact r.injective (by simpa using (marked_items_inj f g m e).symm)
    · have ij: i=j := (marked_mem_iff f g m i j).mp (mem_erase.mp tail).2
      exact False.elim ((mem_erase.mp tail).1 (congrArg g ij))
  · obtain ⟨i,ii,unique⟩:=f.2 x (mem_univ _)
    have diff (j:Agent):x≠g j:=fun e=>mark ⟨j,e.symm⟩
    refine ⟨i,mem_insert_of_mem (mem_erase.mpr ⟨diff i,ii⟩),?_⟩
    intro j jx;exact unique j (mem_erase.mp ((mem_insert.mp jx).resolve_left (diff _))).2

theorem roll_bills (w:G→ℝ) (P:Bills) (f:Full P) (g:Agent→G) (m:∀i,g i∈P i) (r:Equiv.Perm Agent) (i:Agent) :
    val w (roll P g r i)+w (g i)=val w (P i)+w (g (r i)) := by
  have fresh : g (r i)∉(P i).erase (g i):=by
    intro h;exact (mem_erase.mp h).1 (congrArg g ((marked_mem_iff f g m _ i).mp (mem_erase.mp h).2))
  rw [roll,val_insert _ _ _ fresh]
  have sub:val w ((P i).erase (g i))+w (g i)=val w (P i):=sum_erase_add _ _ (m i)
  linarith

theorem roll_heads_fall (w:G→ℝ) (P:Bills) (f:Full P) (g:Agent→G) (m:∀i,g i∈P i)
    (r:Equiv.Perm Agent) (i:Agent) (drop:w (g (r i))≤w (g i)) :
    ∀ x∈roll P g r i,∃ y∈P i,val w ((roll P g r i).erase x)≤val w ((P i).erase y) := by
  have whole:=roll_bills w P f g m r i
  intro x xg
  have sub:val w ((roll P g r i).erase x)+w x=val w (roll P g r i):=sum_erase_add _ _ xg
  rcases mem_insert.mp xg with eq|tail
  · use g i,m i
    have old:val w ((P i).erase (g i))+w (g i)=val w (P i):=sum_erase_add _ _ (m i)
    rw [eq] at sub ⊢
    linarith
  · have old:val w ((P i).erase x)+w x=val w (P i):=sum_erase_add _ _ (mem_erase.mp tail).2
    exact ⟨x,(mem_erase.mp tail).2,by linarith⟩

theorem accepts_roll {v : Agent→G→ℝ} (pos : Positive v) (P:Bills) (ff:Full P)
    (g:Agent→G) (m:∀i,g i∈P i) (r:Equiv.Perm Agent) (i:Agent) (old:Accepts v i P i)
    (gain:v i (g i)≤v i (g (r i))) (loss:∀j,j≠i→v i (g (r j))≤v i (g j)) :
    Accepts v i (roll P g r) i := by
  have move:=roll_bills (v i) P ff g m r i
  have grow:val (v i) (P i)≤val (v i) (roll P g r i):=by linarith
  intro j t hg
  by_cases eq:j=i
  · subst j;exact val_erase_le _ (fun z=>(pos i z).le) _ _ hg
  · obtain ⟨y,mem,gt⟩:=roll_heads_fall (v i) P ff g m r j (loss j eq) t hg
    exact gt.trans ((old j y mem).trans grow)
end AllocationTheory.AllInventory
