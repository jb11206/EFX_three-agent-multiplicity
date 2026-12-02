# Two compatible subset orderings force four allocations

Let m≥3 and consider a complete three-agent market of physical goods with nonnegative additive prices. Suppose for some two rows b,c there do not exist disjoint subsets D,E with b(D)>b(E) and c(D)<c(E), or with b,c reversed. Equivalently, no two subset sums have a strict ranking reversal across those two agents; any overlaps can be cancelled. Then there are at least **four distinct complete labelled EFX allocations**. The third agent's prices need not agree with either of them even on single goods. For m=3 all six labelled bijections are EFX. For m≥4 the lower four is sharp on this restricted domain (the example below). 

## 1. Reduce exactly to two positive generic clones

Put u=b+c componentwise. Every strict subset comparison at either original row is strict in the same direction at u: the other summand is weak in that direction. There are finitely many subset pairs. Tilt u by ε times distinct binary digits 1,2,4,..., with ε>0 small enough to preserve every strict comparison of u and avoid all equalities of unequal subsets. Call this new positive subset-generic row w and use that *identical* row for both original outside agents. Independently tilt the exceptional row A in the same fashion to a positive generic a, preserving all its original strict subset comparisons. A map that is EFX after both changes was EFX before: every failure originally is witnessed by a strict inequality between the whole own packet and one actually erased foreign packet and that sign was preserved. We can therefore construct four at the positive generic profile (a,w,w). This includes original zeros and ties. No strict inequality is inferred in the opposite direction.

## 2. A scalar division and exhaustiveness under a supposed failure

Process goods in nonincreasing w-price order, giving each to a currently lowest w-total among three receptacles. All three are nonempty: the first three positive goods go to different empty receptacles. In each final receptacle the last good placed was cheapest. The total before it arrived was at most every other current total and hence every other final total. Thus every final whole costs at least every one-deletion head of every receptacle at w. Assign A its favourite whole according to a and assign the other two seats both ways to the clones: two distinct full fair maps. In every fair map all seats are nonempty (positive prices and m≥3; if a row were empty some other receipt would have at least two goods). The free involution swapping the clone agents preserves fairness, so fewer than four fair maps would mean **exactly these two** labelled maps, both on this one fully w-acceptable partition. If A accepted another seat on that partition both assignments at it would also be fair, giving four. Thus within either incumbent A has no acceptable alternate.

## 3. Exact previously proved all-inventory cutter inputs

At the positive generic row a take an actual ordered maximum of the admissible two-seat cutter potential for A, giving a complete partition P,Q,R with a(P)<a(Q). The checked interface is `AllInventory.maximal_admissible_ordered`. In the matching branch `matched_at_potential` (or `matched_alternate`) produces a fair map with an actual different acceptable seat for A on that same map. It must be one of the two incumbents and is impossible by §2. For the unmatched branch write s for that same stock. Three genuine all-inventory facts suffice; no finite 8/9 price charts or assumed global matched-output theorem are used:

* `Stock.middle`: two different full fair allocations with A holding **exactly Q**.
* `terminal_data` and `Stock.mixed`: for a w-cheapest g in R, writing h=w(R−g), we have h>w(P),w(Q). There exists p₀∈P such that w(P−p₀)+w(g)>h. We may choose a w-cheapest p∈P instead because its deletion maximises the remaining whole. Q is nonempty since a(Q)>a(P)≥0; take q∈Q w-cheapest. Positivity and physical disjointness of P,Q,R hold throughout. The two exterior terminal-data witnesses choose the same g because w is subset-generic; alternatively their erased head and atom prices agree even across ties.
* The exact per-head reserve lemma `Stock.shadow_two`: for T⊆P∪Q with a(T)>a(P), take for either exterior row its actual two reserve banks R−g and ((P∪Q)−T)+g. If BOTH banks buy every actual deletion head of T at that row, and likewise at the other row, there are two different full fair allocations with A holding **exactly T**. This follows by the checked two-independent-divider lemma `two_maps_at_protected_bank`; the two reserve partitions may be the same and it still gives two labelled maps. This is a theorem for every m=k+3 at arbitrary positive prices, not a 3×9 interpolation or an existence assumption.

## 4. One or the other of two real added atoms must work

Write H(D)=max_{z∈D} w(D−z). First take T=Q∪{p}. Then a(T)>a(P) and T≠Q. The second reserve costs w(P−p)+w(g)>h. If H(T)≤h both banks pay, so there are two maps with A:T in addition to the two with A:Q, proving four.

In the opposite case H(Q+p)>h. The head erasing p costs w(Q)<h. The largest of the other heads erases a true q that is cheapest in Q; hence w(Q−q)+w(p)>h>w(P), and this also implies w(p)>w(q) since w(Q)<h. In particular w(Q−q)>w(P−p). Now choose T'=P∪{q}. Its largest head costs w(P), as q is cheaper than every item of P. Thus H(T')=w(P)<h<w(P−p)+w(g)<w(Q−q)+w(g). These are exactly the two required reserve payments. Also a(T')=a(P)+a(q)>a(P), and T'≠Q since an actual p of P belongs to T' and not Q. Again two maps with A:T' and two with A:Q give four. All counts name actual physical labels. This closes the unmatched branch and the proof.


## Sharpness

Use the positive-perturbation construction in [one-exception-four.md](one-exception-four.md): the two high-bid rows there have compatible subset comparisons on the entire inventory. It has exactly four complete labelled EFX allocations at every inventory size at least four.
