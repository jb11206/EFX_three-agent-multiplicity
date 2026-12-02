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

namespace Cycled
set_option maxHeartbeats 1000000 in
private theorem cycleRotate : ∀ f : A→A,Function.Bijective f → (∀i,f i≠i) → ∀ i j : A,j≠i→j≠f i→
    ∃ q:A→A,Function.Bijective q ∧ (∃ t,q t≠t) ∧ (∃ t,q t≠f t) ∧
        ∀ t,q t=t ∨ q t=f t ∨ (t=i ∧ q t=j) := by decide

theorem cycle_options {v:Market} (p:Pair v) (r:Equiv.Perm A) (mov:∀i,r i≠i)
    (cy : ∀j,packet p.Y j=packet p.X (r j))
    (i j : A) : Accepts v i (packet p.X) j ↔ j=i ∨ j=r i := by
  have nn : Nonnegative v := fun s t=>(p.positive s t).le
  have own (t:A) : Accepts v t (packet p.X) t := packet_efx nn p.oldX t
  have board : packet p.Y = reorder (packet p.X) r := funext cy
  have rot (t:A) : Accepts v t (packet p.X) (r t) :=
    (AllInventory.accepts_reorder v t _ r t).mp (board ▸ (packet_efx nn p.oldY t))
  constructor
  · intro ac;by_contra! diff
    obtain ⟨q,bij,⟨t,t1⟩,⟨s,s1⟩,ok⟩:=cycleRotate r r.bijective mov i j diff.1 diff.2
    let e:=Equiv.ofBijective q bij
    have grant (k:A) : Accepts v k (packet p.X) (e k) := by
      change Accepts v k (packet p.X) (q k);rcases ok k with eq|eq|⟨rfl,eq⟩
      · rw [eq];exact own k
      · rw [eq];exact rot k
      · rw [eq];exact ac
    rcases p.only_packets _ (AllInventory.full_reorder _ (packet_full p.X) e)
        (AllInventory.fair_reordered v _ e grant) with same|same
    · exact t1 (packet_separates _ p.surjX (congrFun same t))
    · exact s1 (packet_separates _ p.surjX ((congrFun same s).trans (cy s)))
  · rintro (s|s) <;> rw [s]
    · exact own i
    · exact rot i

theorem cycle_quote {v:Market} (p:Pair v) (m:Marks p) (r:Equiv.Perm A) (mov:∀i,r i≠i)
    (cy : ∀j,packet p.Y j=packet p.X (r j))
    (i j:A) (seat : j=i ∨ j=r i) : m.floor i≤val (v i) (packet p.X j) := by
  let e : Equiv.Perm A := if m.side i then r else Equiv.refl _
  have B : p.board (m.side i) = reorder (packet p.X) e := by
    cases hs:m.side i
    · simp [e,Pair.board,hs];rfl
    · simp [e,Pair.board,hs];exact funext cy
  have ac : Accepts v i (packet p.X) (e (m.other i)) :=
    (AllInventory.accepts_reorder v i _ e _).mp (B ▸ m.grant i)
  have old : e i=i ∨ e i=r i := by cases hs:m.side i <;>simp [e,hs]
  have alt := (cycle_options p r mov cy _ _).mp ac
  have diff : e (m.other i)≠e i := fun same=>m.away i (e.injective same)
  have own := m.own i;have altpay:=m.alt i
  rw [B] at own altpay
  change m.floor i≤val (v i) (packet p.X (e i)) at own
  change m.floor i≤val (v i) (packet p.X (e (m.other i))) at altpay
  rcases (show j=e i ∨ j=e (m.other i) from by
    rcases old with E|E <;> rcases alt with F|F <;> rcases seat with S|S <;> grind) with eq|eq
  · exact eq ▸ own
  · exact eq ▸ altpay

private noncomputable def idxPerm (i k j : A) (ik : i≠k) (ij : i≠j) (kj : k≠j) : Equiv.Perm A := by
  apply Equiv.ofBijective (![i,k,j] : A→A)
  fin_cases i <;> fin_cases k <;> fin_cases j <;> first | contradiction | decide

theorem board_cap {v:Market} (p:Pair v) (m:Marks p) (i j k:A) (ij:i≠j) (ik:i≠k) (jk:j≠k)
    (T:Board) (ft:AllInventory.Full T) (grant:Accepts v j T j) :
    val (v i) (T i)≤m.floor i ∨ val (v i) (T k)≤m.floor i := by
  let pi := Equiv.swap (0:A) i
  have p0 : pi 0=i := Equiv.swap_apply_left ..
  let u := AllInventory.rowPrice pi v
  have positive : AllInventory.Positive u := fun a g=>p.positive (pi a) g
  let q := idxPerm i k j ik ij jk.symm
  have f : AllInventory.Full (![T i,T k,T j] : Board) := by
    have e : (![T i,T k,T j] : Board)=reorder T q := by funext a;fin_cases a <;>rfl
    exact e ▸ AllInventory.full_reorder _ ft q
  have nz : pi.symm j≠0 := fun h=>ij (by simpa [p0] using (congrArg pi h).symm)
  have cap := BareSpecial.Cuts.ordinary_cap u positive (m.actual i) (T i) (T k) (T j) f (pi.symm j) nz
    (by change CrossingScalar.Pays (v (pi (pi.symm j))) (T j) (T i);rw [Equiv.apply_symm_apply];exact grant i)
    (by change CrossingScalar.Pays (v (pi (pi.symm j))) (T j) (T k);rw [Equiv.apply_symm_apply];exact grant k)
  simpa [u,AllInventory.rowPrice,p0] using cap

private theorem inP (X : Owner) (g : G) (a : A) : g∈packet X a ↔ X g=a :=
  ⟨fun h=>(mem_filter.mp h).2,fun e=>mem_filter.mpr ⟨mem_univ _,e⟩⟩
private theorem trio : ∀ a b c:A,a≠b→a≠c→b≠c→∀j,j=a ∨ j=b ∨ j=c := by decide
private theorem threeTurns : ∀ f:A→A,Function.Bijective f → (∀i,f i≠i) → ∀b,
    b≠f b ∧ b≠f (f b) ∧ f b≠f (f b) ∧ f (f (f b))=b := by decide

private theorem peak_exit {v:Market} (p:Pair v) (m:Marks p) {T:Owner} (old:Fair v T)
    {i a b:A} (ia:i≠a) (ib:i≠b) (ab:a≠b) {h x:G}
    (bare : packet T b={h}) (xa:T x=a)
    (untouched : m.floor i<val (v i) (packet T i)) (cheap : m.floor i≤v i h)
    (above : v a h≤val (v a) ((packet T a).erase x))
    (peak : ∀ j g,g∈packet T j → val (v a) ((packet T j).erase g)≤val (v a) ((packet T a).erase x)) :
    False := by
  let Z := send T b x
  have ab' : T x≠b := xa ▸ ab
  have donated : packet Z a=(packet T a).erase x := xa ▸ packet_send_from T b x ab'
  have taken : packet Z b={x,h} := by rw [packet_send_to T b x ab',bare]
  have idle (j:A) (ja:j≠a) (jb:j≠b) : packet Z j=packet T j := packet_send_unmoved T b x (xa ▸ ja) jb
  have xh : x≠h := by
    have H : T h=b := (inP _ _ _).mp (bare ▸ mem_singleton_self _)
    intro eq;exact ab (xa.symm.trans ((congrArg T eq).trans H))
  have xm : x∈packet T a := (inP _ _ _).mpr xa
  have wide := others_wide p old (show width T b=1 by simp [width,bare]) ab
  obtain ⟨t,tm⟩ : ((packet T a).erase x).Nonempty := by
    apply Finset.card_pos.mp;rw [card_erase_of_mem xm];change 2≤(packet T a).card at wide;omega
  have xcost : v a x ≤ val (v a) ((packet T a).erase t) :=
    Finset.single_le_sum (fun y _=>(p.positive a y).le) (mem_erase.mpr ⟨Ne.symm (mem_erase.mp tm).1,xm⟩)
  have payx := xcost.trans (peak a t (mem_erase.mp tm).2)
  have guard : Accepts v a (packet Z) a := by
    intro j g gm;by_cases ja:j=a
    · subst j;exact AllInventory.val_erase_le _ (fun t=>(p.positive a t).le) _ _ gm
    rw [donated];by_cases jb:j=b
    · subst j;rw [taken] at gm ⊢
      rcases (by simpa using gm : g=x ∨ g=h) with rfl|rfl
      · simpa [xh,Ne.symm xh,AllInventory.val] using above
      · simpa [xh,Ne.symm xh,AllInventory.val] using payx
    · rw [idle j ja jb] at gm ⊢;exact peak j g gm
  have fresh : m.floor i < val (v i) (packet Z b) := by
    rw [taken,AllInventory.val_insert _ _ _ (by simpa using xh)]
    simp only [AllInventory.val,Finset.sum_singleton];linarith [p.positive i x]
  rcases board_cap p m i a b ia ib ab _ (packet_full Z) guard with c|c
  · rw [idle i ia ib] at c;exact untouched.not_ge c
  · exact fresh.not_ge c

theorem bare_three_cycle {v:Market} (p:Pair v) (m:Marks p) (r:Equiv.Perm A)
    (mov:∀i,r i≠i) (cy:∀j,packet p.Y j=packet p.X (r j))
    {b:A} {h:G} (bare:packet p.X b={h}) : False := by
  classical
  let a:=r b;let d:=r a
  obtain ⟨ba,bd,ad,db⟩:=threeTurns r r.bijective mov b
  change b≠a at ba;change b≠d at bd;change a≠d at ad;change r d=b at db
  have inj := packet_separates _ p.surjX
  have pk_ne {j:A} (jb:j≠b) : packet p.X j≠{h} := fun eq=>jb (inj (eq.trans bare.symm))
  have floorB : m.floor b=v b h := by
    have up:=cycle_quote p m r mov cy b b (Or.inl rfl)
    rw [bare] at up;apply le_antisymm (by simpa [AllInventory.val] using up)
    apply atom_le_floor p m b h (Or.inr ?_);rw [cy];exact pk_ne (Ne.symm ba)
  have floorD : m.floor d=v d h := by
    have up:=cycle_quote p m r mov cy d b (Or.inr db.symm)
    rw [bare] at up;apply le_antisymm (by simpa [AllInventory.val] using up)
    exact atom_le_floor p m d h (Or.inl (pk_ne (Ne.symm bd)))
  have strictOld {i j:A} (ib : m.floor i=v i h) (jb:j≠b) (q : j=i ∨ j=r i) :
      m.floor i < val (v i) (packet p.X j) := by
    apply lt_of_le_of_ne (cycle_quote p m r mov cy i j q)
    intro eq
    have pe : val (v i) (packet p.X j)=val (v i) {h} := by simp [AllInventory.val] at eq ⊢;linarith
    exact pk_ne jb (p.generic i pe)
  have den : ¬Accepts v a (packet p.X) b := fun ok=>
    ((cycle_options p r mov cy a b).mp ok).elim ba bd
  unfold Accepts at den;push_neg at den
  obtain ⟨j,g,gm,lt⟩:=den
  let score := fun t:G=>val (v a) ((packet p.X (p.X t)).erase t)
  obtain ⟨x,_,maxi⟩:=exists_max_image (univ:Finset G) score univ_nonempty
  have pk (k:A) (t:G) (hg:t∈packet p.X k) : val (v a) ((packet p.X k).erase t)≤score x := by
    have U:=maxi t (mem_univ _);rw [show score t=val (v a) ((packet p.X k).erase t) by
      simp only [score,(inP _ _ _).mp hg]] at U;exact U
  have high : v a h<score x := by
    have hlt : v a h<val (v a) ((packet p.X j).erase g) := by simpa [bare,AllInventory.val] using lt
    exact hlt.trans_le (pk j g gm)
  rcases trio b a d ba bd ad (p.X x) with xb|xa|xd
  · have xh : x=h := mem_singleton.mp (bare ▸ (inP _ _ _).mpr xb)
    have zero : score x=0 := by unfold score;rw [xb,bare,xh];simp [AllInventory.val]
    exact (not_lt_of_ge (p.positive a h).le) (zero ▸ high)
  · have sx : score x=val (v a) ((packet p.X a).erase x) := by simp [score,xa]
    exact peak_exit p m p.oldX (Ne.symm ad) (Ne.symm bd) (Ne.symm ba) bare xa
      (strictOld floorD (Ne.symm bd) (Or.inl rfl)) floorD.le
      (sx ▸ high.le) (fun k t tm=>sx ▸ pk k t tm)
  · have ybare : packet p.Y d={h} := by rw [cy,db,bare]
    have receive : packet p.Y a=packet p.X d := cy a
    have yx : p.Y x=a := (inP _ _ _).mp (receive.symm ▸ (inP _ _ _).mpr xd)
    have sy : score x=val (v a) ((packet p.Y a).erase x) := by simp [score,receive,xd]
    have old : m.floor b<val (v b) (packet p.Y b) := by
      rw [cy];exact strictOld floorB (Ne.symm ba) (Or.inr rfl)
    apply peak_exit p m p.oldY ba bd ad ybare yx old floorB.le (sy ▸ high.le)
    intro k t tm;rw [cy] at tm ⊢;rw [←sy];exact pk _ _ tm

end Cycled
end AllocationTheory.Singletons
