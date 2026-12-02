import Std
namespace IntegralBounds

def Anti (u : Nat → Prop) (l : Int) : Prop :=
  if 0 < l then ¬u l.natAbs else u l.natAbs
def Clause (u : Nat → Prop) : List Int → Prop
  | [] => False
  | l :: ls => Anti u l → Clause u ls
def Licensed (u : Nat → Prop) (db : Nat → List Int) (n : Nat) : Prop :=
  ∀ j, j < n → Clause u (db j)
theorem clause_iff (u : Nat → Prop) (ls : List Int) :
    Clause u ls ↔ ¬ (∀ l ∈ ls, Anti u l) := by
  induction ls with
  | nil => simp [Clause]
  | cons l ls ih =>
    simp only [Clause, ih, List.forall_mem_cons]
    constructor
    · intro h q; exact h q.1 q.2
    · intro h hn hs; exact h ⟨hn,hs⟩
theorem hit {u : Nat → Prop} {ls : List Int} {l : Int} (mem : l ∈ ls)
    (yes : ¬ Anti u l) : Clause u ls :=
  (clause_iff _ _).mpr (fun h => yes (h _ mem))
def Range (P : Nat → Prop) (a b : Nat) := ∀ j, a ≤ j → j < b → P j
theorem one {P : Nat → Prop} (a : Nat) (p : P a) : Range P a (a+1) := by
  intro j lo hi; have e : j=a := by omega
  exact e ▸ p
theorem join {P : Nat → Prop} {a b c : Nat} (x : Range P a b) (y : Range P b c) :
    Range P a c := by
  intro j lo hi; by_cases mid : j < b
  · exact x j lo mid
  · exact y j (by omega) hi
end IntegralBounds
