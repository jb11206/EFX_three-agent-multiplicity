import MinimumMultiplicity.AllocationTheory.FloorTrim
import MinimumMultiplicity.AllocationTheory.PotentialRestriction

namespace AllocationTheory.AllInventory
open Finset
open AllocationTheory.CrossingScalar (Pays)
open AllocationTheory.FloorTrim (Cut)
variable {k : Nat}
local notation "G" => Fin (k+3)
local notation "Price" => (Agent → G → ℝ)
local notation "Bills" => (Agent → Finset G)

private theorem cutFull {F D E : Finset G} (c : Cut univ F D E) :
    Full (![F,D,E] : Bills) := by
  refine full_three F D E c.fd c.fe c.de ?_
  intro g
  have m : g ∈ F∪D∪E := by simp [c.full]
  rcases mem_union.mp m with h | h
  · rcases mem_union.mp h with f | d
    · exact Or.inl f
    · exact Or.inr (Or.inl d)
  · exact Or.inr (Or.inr h)

theorem trim_to_maximal_stock (v : Price) (p : Positive v) {b : ℝ}
    (max : MaximalPotential v b) (F D E : Finset G)
    (c : Cut univ F D E) (ef : val (v 0) F=b) (high : b<val (v 0) D)
    (j : Agent) (j0 : j≠0) (jf : Pays (v j) E F) (jd : Pays (v j) E D) :
    ∃ K R : Finset G, K⊆D ∧
      Admissible v (![F,K,R] : Bills) ∧ potential v (![F,K,R] : Bills)=b ∧
      b<val (v 0) K := by
  have up (F D E : Finset G) (ci : Cut univ F D E) :
      val (v 0) F≤b ∨ val (v 0) D≤b ∨ val (v 0) E≤b := by
    obtain ⟨t,ht⟩ := minimum_cut_le_maximal v p max _ (cutFull ci)
    fin_cases t
    · exact Or.inl ht
    · exact Or.inr (Or.inl ht)
    · exact Or.inr (Or.inr ht)
  obtain ⟨K,R,kd,cr,kh,fk,fr,kf,kr,rF,rK⟩ :=
    FloorTrim.trim (v 0) (v j) (p 0) (fun x => (p j x).le) univ F D E b c ef high up jf jd
  let T : Bills := ![F,K,R]
  have FullT : Full T := cutFull cr
  have aF : Accepts v 0 T 0 := by
    intro q g mem
    fin_cases q
    · exact val_erase_le (v 0) (fun x => (p 0 x).le) g F mem
    · exact fk g mem
    · exact fr g mem
  have aK : Accepts v 0 T 1 := by
    intro q g mem
    fin_cases q
    · exact kf g mem
    · exact val_erase_le (v 0) (fun x => (p 0 x).le) g K mem
    · exact kr g mem
  have ac : Accepts v j T 2 := by
    intro q g mem
    fin_cases q
    · exact rF g mem
    · exact rK g mem
    · exact val_erase_le (v j) (fun x => (p j x).le) g R mem
  have out : Accepts v 1 T 2 ∨ Accepts v 2 T 2 := by
    fin_cases j
    · exact False.elim (j0 rfl)
    · exact Or.inl ac
    · exact Or.inr ac
  change b < val (v 0) K at kh
  have pot : potential v T=b := by
    change min (val (v 0) F) (val (v 0) K)=b
    rw [ef,min_eq_left kh.le]
  exact ⟨K,R,kd,⟨FullT,aF,aK,out⟩,pot,kh⟩

theorem trimmed_stock_exits (v : Price) (p : Positive v) {b : ℝ}
    (max : MaximalPotential v b) (F K R : Finset G)
    (ad : Admissible v (![F,K,R] : Bills)) (pot : potential v (![F,K,R] : Bills)=b)
    (orders : val (v 0) F<val (v 0) K) :
    (∃ p' : Equiv.Perm Agent, EFX v (reorder (![F,K,R] : Bills) p')) ∨ TwoWith v K := by
  let T : Bills := ![F,K,R]
  have bound : ∀ Y, Admissible v Y → potential v Y≤potential v T := by
    obtain ⟨_,_,_,best⟩ := max
    intro Y hy
    exact (best Y hy).trans_eq pot.symm
  by_cases matchP : MatchingPattern (fun i j => Accepts v i T j)
  · left
    rcases matchP with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
    · exact ⟨Equiv.ofBijective ![0,1,2] (by decide),fair_reordered v T _
        (by intro i;fin_cases i <;> assumption)⟩
    · exact ⟨Equiv.ofBijective ![0,2,1] (by decide),fair_reordered v T _
        (by intro i;fin_cases i <;> assumption)⟩
    · exact ⟨Equiv.ofBijective ![1,0,2] (by decide),fair_reordered v T _
        (by intro i;fin_cases i <;> assumption)⟩
    · exact ⟨Equiv.ofBijective ![1,2,0] (by decide),fair_reordered v T _
        (by intro i;fin_cases i <;> assumption)⟩
  · right
    have ordered : val (v 0) (T 0)<val (v 0) (T 1) := orders
    obtain ⟨g,t,dg,dt⟩ := terminal_data v p T ad ordered bound matchP
    exact two_in_terminal_middle v p T ad ordered bound dg dt

theorem expensive_exact_floor_displays (v : Price) (p : Positive v) {b : ℝ}
    (max : MaximalPotential v b) (F D E : Finset G)
    (c : Cut univ F D E) (ef : val (v 0) F=b) (high : b<val (v 0) D)
    (j : Agent) (j0 : j≠0) (jf : Pays (v j) E F) (jd : Pays (v j) E D) :
    ∃ Z : Bills, Full Z ∧ EFX v Z ∧
      ∃ i : Agent, Z i⊆D ∧ b<val (v 0) (Z i) := by
  obtain ⟨K,R,kd,ad,pot,kh⟩ := trim_to_maximal_stock v p max F D E c ef high j j0 jf jd
  have order : val (v 0) F < val (v 0) K := by rwa [ef]
  rcases trimmed_stock_exits v p max F K R ad pot order with ⟨r,fair⟩ | ⟨X,Y,fx,ex,_,_,xk,_,_⟩
  · let T : Bills := ![F,K,R]
    have rk : (reorder T r) (r.symm 1)=K := by simp [reorder,T]
    exact ⟨reorder T r,full_reorder T ad.1 r,fair,r.symm 1,by rwa [rk],by rwa [rk]⟩
  · exact ⟨X,fx,ex,0,by rwa [xk],by rwa [xk]⟩

theorem exact_floor_avoids_known_receipts (v : Price) (p : Positive v) {b : ℝ}
    (max : MaximalPotential v b) (F D E : Finset G)
    (c : Cut univ F D E) (ef : val (v 0) F=b)
    (j : Agent) (j0 : j≠0) (jf : Pays (v j) E F) (jd : Pays (v j) E D)
    (Listed : Finset G → Prop)
    (covers : ∀ Z : Bills, Full Z → EFX v Z → ∀ i, Listed (Z i))
    (avoids : ∀ K : Finset G, K⊆D → ¬ Listed K) :
    val (v 0) D≤b := by
  by_contra! hd
  obtain ⟨Z,full,fair,i,hd0,_⟩ :=
    expensive_exact_floor_displays v p max F D E c ef hd j j0 jf jd
  exact avoids _ hd0 (covers Z full fair i)

end AllocationTheory.AllInventory
