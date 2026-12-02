# Appendix: Two maxima on the same allocation

This appendix proves the inventory-independent exclusion used in the three-agent lower bound. It explains why two agents whose own bundles both disappear from the other allocation cannot both attain their two-seat maxima on the same allocation. It also gives the resulting exclusion of two allocations with no physical bundle in common.

## 1. Notation and the two-seat principle

Let \(M\) be a finite set of at least three indivisible goods. The three agents have strictly positive additive valuations, and each agent assigns different values to different subsets of \(M\). Write \(i(S)\) for agent \(i\)'s value of \(S\). Every bundle and every deletion is physical: two labels of equal status are still different goods.

For a nonempty set \(S\), write
\[
H_i(S)=\max_{s\in S} i(S\setminus\{s\}).
\]
An agent *accepts* a bundle of a given partition if its value is at least the value of every one-good deletion from every other bundle in that partition. Equivalently, one can also test deletions from the proposed own bundle, which never obstruct acceptance. The whole bundle of greatest value is always acceptable. An assignment of all three bundles to accepting agents is exactly a complete labelled EFX allocation. In a positive EFX allocation all bundles are nonempty: an empty bundle would require all rivals to have size at most one, which cannot cover at least three goods.

For a specified agent \(i\), a partition \(S\mid T\mid R\) is *admissible for \(i\)* if \(i\) accepts both \(S\) and \(T\), and at least one of the other two agents accepts \(R\). Its two-seat value is \(\min\{i(S),i(T)\}\). Let \(b_i\) be the maximum of these values. An EFX allocation is *attaining for \(i\)* if \(i\) accepts an alternative bundle there and the smaller of the values of that bundle and her own is \(b_i\). These conditions imply that both bundles have value at least \(b_i\). Conversely, if both meet this bound and are acceptable, their minimum is exactly \(b_i\): together with the third agent's own acceptable receipt they give an admissible partition.

We use the following two-seat principle. It is stated in its physical form because the second conclusion is essential at equality.

> **Maximal two-seat principle.** For a given agent \(i\), the maximum exists. Either a complete EFX allocation attains it, or there are two distinct complete labelled EFX allocations giving \(i\) the same receipt. More precisely, for an admissible partition attaining \(b_i\) with distinguished receipts \(S,T\) ordered by \(i(S)<i(T)\), either that very partition has an EFX labelling or there are two distinct complete EFX allocations giving \(i\) the physical bundle \(T\).

All subsequent uses of the principle have precisely the hypotheses stated here. In particular, whenever the only two EFX allocations give \(i\) different receipts, the repeated-receipt alternative is impossible.

### Scalar balancing and two support rules

First, a scalar balancing observation. For one additive valuation, maximise the smaller value over two-way splits of a given set. If the smaller side fails a literal deletion of the larger, transfer the deleted good from the larger side to the smaller. Positivity and the failed inequality make both resulting values strictly greater than the old minimum, a contradiction. One may restrict the maximisation to splits with both values at least any already feasible threshold. The same transfer proof works: both values stay above the threshold. If a chooser values both sides of *some* complete split at least \(d\), the chooser values the better side of *every* split at least \(d\), because the total is at least \(2d\).

There is a useful crossing version. Fix an old split \(U\mid V\) and a scalar threshold \(h\) that pays all the heads of both \(U\) and \(V\). A new split *crosses* the old one if each new side meets each old side. Given a crossing split with both values strictly above \(h\), maximise the smaller value among crossing splits above \(h\). If the same transfer destroyed crossing, the donor after the transfer would be a proper subset of one old side: it lost its last good from the other old side, and the recipient still has a good from the former. The donor would then be worth at most \(h\), contrary to the failed-deletion inequality. Thus crossing can be maintained while balancing.

**Strict support.** If an outsider accepts one bundle of a complete partition, the other two bundles cannot both be worth more than \(b_i\) to \(i\). Indeed, if all three bundles were worth more than \(b_i\), maximise the sorted triple of scalar bundle values lexicographically among all cuts with this property. Whenever a lower-valued bundle fails a deletion of a higher-valued bundle, transfer that deleted good. Both affected bundles then exceed the lower old value; the unaffected bundle is unchanged, so the sorted triple strictly improves. Thus a maximiser has all three bundles acceptable to \(i\), and any outsider may choose a favourite as the third bundle of an admissible partition, contradicting maximality of \(b_i\).

Now suppose an outsider accepts \(R\) while the other bundles \(S,T\) both exceed \(b_i\). If \(i(S)<i(T)\), trim \(T\) to an inclusion-minimal subset worth more than \(i(S)\) and move the discarded goods to \(R\). The two distinguished receipts now pay each other's heads. The outsider remains accepting, since her own receipt grew and the rival shrank. If either distinguished receipt fails a deletion of the remaining bundle, all three whole values exceed \(b_i\), already ruled out. Otherwise the partition is admissible above \(b_i\), also impossible. If \(i(S)=i(T)\), the two receipts already pay each other's heads and no trimming is needed. This proves strict support. It follows that if the two other agents already accept their assigned bundles and \(i\)'s receipt is worth more than \(b_i\), then both rivals are worth at most \(b_i\) to \(i\) and \(i\) accepts as well.

**Exact support.** Suppose that the only complete EFX allocations are \(X,Y\), that \(X_i\neq Y_i\), and that an outsider accepts \(E\) in a full partition \(K\mid D\mid E\) where \(i(K)=b_i<i(D)\). Trim \(D\) to an inclusion-minimal \(T\subseteq D\) above \(b_i\) and add the discarded goods to \(E\), obtaining \(E'\). All heads of \(T\) are at most \(b_i\) to \(i\). The same holds for heads of \(E'\): if \(i(E'\setminus\{g\})>b_i\), moving \(g\) to \(K\) gives three bundles all worth more than \(b_i\), which was ruled out above. The two distinguished seats \(K,T\) therefore both accept, and the outsider still accepts her enlarged \(E'\). This is an admissible maximum with strictly ordered distinguished values. By the maximal two-seat principle it has an EFX labelling, since \(i\) changes receipt between the only two EFX allocations.

In particular, suppose \(K\) occurs in \(X\) but nowhere in \(Y\), and the contemplated assignment keeps \(K\) at its old owner \(i\). If \(i(K)=b_i\), any rival \(D\) worth more than \(b_i\), with the other outsider already accepting, must contain an old whole bundle of \(X\) worth more than \(b_i\) to \(i\): the trimmed \(T\) is such a bundle. Thus, at a retained \(K\) worth at least \(b_i\), it suffices that both other agents accept and no rival contain an above-\(b_i\) old whole bundle. This follows from exact support at equality and strict support above equality. In particular it applies when both new rivals split both old exterior bundles. Below, this test is used only when \(K\) occurs nowhere in \(Y\).

## 2. The double-attainment exclusion

**Proposition.** Suppose that \(X,Y\) are the only two complete labelled EFX allocations, all bundles of \(X\) are nonempty, and the bundles of two distinct agents in \(X\) each have size at least two and occur nowhere in \(Y\). Those two agents cannot both attain their maxima on \(X\). No absence condition is imposed on the third bundle of \(X\).

In the proof, \(X=(A:F,B:P,C:Q)\) after relabelling the active agents. The bundles \(F,P\) are absent from \(Y\), but \(Q\) can occur there. Assume both \(A\) and \(B\) attain on \(X\).

### Orienting the acceptance graph

Put an arrow \(i\to j\) when \(j\neq i\) and \(i\) accepts \(X_j\). A directed cycle would give a different EFX labelling of \(X\)'s partition by assigning every agent in the cycle its successor's bundle. It differs from \(X\), since the three nonempty physical bundles are disjoint, and from \(Y\), since it displays \(F\) and \(P\). There is therefore no directed cycle. Both active agents have outgoing arrows. Consequently the third agent \(C\) has none: following outgoing arrows in a finite graph where every vertex has one would give a cycle. Write \(c=H_C(Q)\). Because \(C\) accepts neither \(F\) nor \(P\), both \(C(F)\) and \(C(P)\) are strictly below the common acceptance threshold. That threshold is \(c\): neither \(H_C(F)\) nor \(H_C(P)\) can exceed both \(C(F)\) and \(C(P)\). Thus
\[
C(F),\,C(P)<c=H_C(Q).
\tag{1}
\]
In particular \(Q\) has at least two goods.

The two active agents cannot point to each other. Up to interchanging them, the only possibilities are a fork \(A\to C\leftarrow B\), or a path \(B\to A\to C\), possibly with an additional arrow \(B\to C\). We first rule out the fork, then obtain the numerical consequences of the path.

### The fork is impossible

Consider an active agent \(A\) who accepts \(Q\) but not \(P\). Then \(A(P)<b_A\le A(F)\): every acceptable receipt pays the common acceptance threshold, and the rejected \(P\) falls strictly below it.

Here is a divider argument with \(F\) fixed at \(A\). Suppose \(C\) has a raw split of \(P\cup Q\) into two nonempty pieces each worth at least \(H_C(F)\), and suppose \(B(P)+B(Q)\ge 2H_B(F)\). Balance the raw split for \(C\) without losing its floor, and let \(B\) pick the preferred whole. Then \(B\)'s chosen side pays \(F\)'s heads, and \(C\)'s other side pays all needed heads by scalar balance and its floor. Neither piece of a scalar EFX split for \(C\) can contain all of \(Q\): the opposite piece would be contained in \(P\), too cheap to pay the largest actual head \(c\) of \(Q\) by (1). The only possible above-\(b_A\) old co-bundle at \(F\) is \(Q\), since \(A(P)<b_A\). As both outsiders accept, strict or exact support now keeps \(A:F\). This is a new allocation: the old \(Q\) has been split and \(F\) is absent from \(Y\). We conclude that the two stated divider and chooser conditions cannot hold together.

If the graph were a fork, \(B\) would accept both \(P\) and \(Q\), giving \(B(P)+B(Q)\ge 2H_B(F)\). The old split \(P\mid Q\) would then be a forbidden raw split at \(C\) whenever \(C(P)\ge H_C(F)\), because \(C(Q)>C(F)\) by (1). Hence \(C(P)<H_C(F)\). By interchanging the two active agents we also obtain \(C(F)<H_C(P)\). This contradicts \(H_C(F)\le C(F)\) and \(H_C(P)\le C(P)\). Thus we may choose the path orientation with \(A\) accepting \(Q\) but not \(P\), and \(B\) accepting \(F\).

### First donor comparison and the sender's strict preference

Fix a \(C\)-cheapest \(q\in Q\) and a \(C\)-cheapest \(p\in P\), so that \(c=C(Q\setminus\{q\})\) and \(H_C(P)=C(P\setminus\{p\})\). The donation
\[
(A:F,\;B:P\cup\{q\},\;C:Q\setminus\{q\})
\]
forces the strict comparison
\[
c<H_C(P)+C(q).
\tag{2}
\]
To see this, suppose the inequality fails. Agent \(B\)'s own receipt grows and the rival \(Q\) shrinks. Agent \(C\)'s receipt pays all heads of \(F\) by (1), and those of \(P\cup\{q\}\) because they are bounded by the larger of \(C(P)\) and \(H_C(P)+C(q)\). Indeed deleting \(q\) gives the first bound, and deleting any old good gives the second. The prospective rivals to \(F\) each miss part of \(Q\), since \(Q\setminus\{q\}\neq\varnothing\), and \(P\) is cheap to \(A\). The support rule with \(A:F\) therefore gives a third EFX allocation, a contradiction. This proves (2).

The physical split \(P\cup\{q\}\mid Q\setminus\{q\}\) now pays the floor \(H_C(F)\) on both sides: the second side has value \(c>C(F)\) and the first has value larger than \(c\) by (2). The earlier divider argument gives
\[
B(P)+B(Q)<2H_B(F).
\tag{3}
\]
Since \(B\) accepts \(P\), it follows that \(B\) cannot also accept \(Q\). Thus the possible extra arrow is absent. The sole alternate in \(B\)'s attainment is \(F\), and \(b_B=\min\{B(P),B(F)\}\).

In fact
\[
B(P)=b_B<B(F).
\tag{4}
\]
Suppose \(B(P)>b_B\). Keep \(P\) at \(B\), and let \(C\) divide \(F\cup Q\) while \(A\) chooses. If there is a raw split paying \(H_C(P)\) on both sides at \(C\), balance it as before. The chooser pays \(P\)'s heads because \(A\) accepts both \(F\) and \(Q\), whence \(A(F)+A(Q)\ge2H_A(P)\). Again scalar balance for \(C\) splits \(Q\), this time because \(C(F)<c\). Strict support at \(B:P\) then gives an allocation different from both \(X\) and \(Y\). Otherwise the raw split \(F\cup\{q\}\mid Q\setminus\{q\}\) must have \(C(F\cup\{q\})<H_C(P)\), since \(C(Q\setminus\{q\})=c>C(P)\). Give \(F\cup\{q\}\) to \(A\) and \(Q\setminus\{q\}\) to \(C\). Agent \(A\) gains and sees \(Q\) shrink; \(C\) pays the entire new \(A\)-bundle and \(P\)'s heads. Strict support again gives a third. Therefore \(B(P)=b_B\). Distinct-subset values at \(B\) make the other comparison in (4) strict.

### The receiving agent's head comparisons

Let \(f\) be an \(A\)-cheapest good of \(F\), put \(F_0=F\setminus\{f\}\), and write \(h=A(F_0)=H_A(F)\). We first obtain
\[
A(P)+A(Q)<2h,\qquad
A(Q\setminus\{t\})<h\quad(t\in Q).
\tag{5}
\]
For the first inequality, assign \(F\) to \(B\). This receipt is strictly above \(b_B\) by (4), and it is new at \(B\), because the old receipt there was \(P\) and \(F\) is absent from \(Y\). The raw split of \(P\cup Q\) derived from (2) lets \(C\) balance while paying \(H_C(F)\) on both sides. If the total at \(A\) were at least \(2h\), \(A\) could choose a side paying all of \(F\)'s heads as well. Strict support at \(B:F\) then gives a third allocation.

For the second inequality, keep \(B:F\), give \(P\cup\{t\}\) to \(C\), and give \(Q\setminus\{t\}\) to \(A\). By (2) and \(C(t)\ge C(q)\), the new \(C\)-receipt costs more than \(c\) to \(C\). It pays \(F\)'s heads by (1) and the heads of \(Q\setminus\{t\}\) by the definition of \(c\). If \(A(Q\setminus\{t\})\ge h\), agent \(A\) would buy all heads of \(F\) and even the whole of \(P\cup\{t\}\) by the total shortage just proved. This would again yield a third allocation. This proves (5), for every actual \(t\in Q\).

The \(C\)-cheapest good \(q\) also satisfies the following crossed comparison:
\[
H_C(F)+C(q)\le c.
\tag{6}
\]
If not, take a \(C\)-cheapest \(s\in F\) and swap \(s\) with \(q\). In the resulting split of \(F\cup Q\), \(F\setminus\{s\}\cup\{q\}\) is worth more than \(c\) by the supposed failure of (6), and \(Q\setminus\{q\}\cup\{s\}\) is worth more than \(c\) by positivity. The split crosses \(F\mid Q\), since both bundles have size at least two. Balance while retaining crossing at \(C\), with threshold \(c\); this threshold pays all old \(F,Q\) heads by (1). Let \(A\) take the preferred side. It pays the heads of \(P\) since \(A\) accepted \(F\) and \(Q\) before; \(C\)'s other side also pays \(P\)'s heads since \(c>C(P)\). With both outside rows accepting and both old exterior bundles split, exact support at \(B:P\) gives a new allocation. This proves (6).

Consider now the particular crossed swap
\[
(A:F_0\cup\{q\},\;B:P,\;C:(Q\setminus\{q\})\cup\{f\}).
\tag{7}
\]
Agent \(C\) accepts: its receipt is worth at least \(c\), the heads of \(P\) are at most \(c\) by (1), and the heads of \(F_0\cup\{q\}\) are at most \(c\) by (1) and (6). If \(A(q)\ge A(f)\), then \(A\)'s own receipt does not fall in value and the opposing replacement \(q\mapsto f\) is for a no-dearer good at \(A\). Every actual head of the new \(Q\)-bundle is then no dearer than an old \(Q\) head: deleting the new atom gives the old head deleting \(q\); deleting an old atom gives its old head with \(q\) replaced by \(f\). Agent \(A\) would accept, and exact support at \(B:P\) would give a third allocation because (7) splits \(F\) and \(Q\). Hence \(A(q)<A(f)\). In conjunction with (5),
\[
A(Q)=A(Q\setminus\{q\})+A(q)<h+A(f)=A(F).
\]
Agent \(A\)'s sole alternate on \(X\) is \(Q\), so
\[
b_A=A(Q),\qquad H_A(Q)<h\le b_A,\qquad A(P)<h.
\tag{8}
\]
Here \(h\le b_A\) holds because \(A\) accepts \(Q\). The last inequality follows from (5).

The same physical swap (7) now gives a two-good starting set:
\[
\text{there is }d\in Q\setminus\{q\}\text{ with }A(q)+A(d)<A(f).
\tag{9}
\]
Indeed \(A(F_0\cup\{q\})>b_A\) by (5), so \(A\) pays \(P\)'s heads even at its whole value by (8). Agent \(C\) still accepts (7), so \(A\) must fail an actual head of the new \(C\)-bundle, or exact support would again give a third. Deleting \(f\) cannot be that head, since \(A(Q\setminus\{q\})<h\). For an actual deleted \(d\in Q\setminus\{q\}\), the failed head therefore has value
\(A(f)+A(Q)-A(q)-A(d)>A(F_0\cup\{q\})>A(Q)\).
This gives (9).

### The maximal affordable subset

Take an inclusion-maximal \(R\subseteq Q\) satisfying \(|R|\ge2\) and \(A(R)<A(f)\). Such a set exists by (9). It is proper: \(A(Q)\ge h\ge A(f)\), because \(F\) is nonbare and \(f\) is \(A\)-cheapest. Let \(t\) be \(C\)-cheapest in \(R\); write \(D=R\setminus\{t\}\) and \(Z=Q\setminus R\). Consider the full partition
\[
U=F_0\cup\{t\},\qquad V=P\cup D,\qquad W=Z\cup\{f\}.
\]
Both \(A(U)\) and \(A(W)\) exceed \(b_A=A(Q)\): the first by (5) applied to \(t\), and the second by \(A(R)<A(f)\). Thus neither \(B\) nor \(C\) can accept \(V\), by strict support at \(A\).

At \(C\), receipt \(V\) nevertheless pays all of \(U\). In fact (2) and (6) give \(C(F_0)<C(P)\), and \(C(t)\le C(D)\) since \(D\) is nonempty and \(t\) is cheapest in \(R\). It also pays the \(W\)-head obtained by deleting \(f\): \(Z\subseteq Q\setminus\{t\}\), so \(C(Z)\le c<H_C(P)+C(q)\le C(P)+C(D)\). Thus the refusal by \(C\) at \(V\) comes from a head of \(W\) deleting a good of \(Z\). In particular \(C(W)>C(V)\ge C(U)\), and \(C\) accepts \(W\).

Now \(C\) accepts \(W\) and \(A(U)>b_A\), so strict support implies \(A(V)\le b_A\). Also \(B(V)=B(P)+B(D)>b_B\) by (4) and positivity. If \(A\) accepted \(U\), strict support at \(B:V\) would make \(B\) accept \(V\), already ruled out. Hence \(A\) must fail a head of \(W\); it cannot fail \(V\), and deleting \(f\) from \(W\) gives \(Z\subseteq Q\) and value at most \(b_A\). There is therefore a physical \(z\in Z\) with
\[
h+A(t)<A(f)+A(Q)-A(R)-A(z).
\]
By (5), \(A(Q)-A(t)<h\). Combining the two strict inequalities yields \(A(R\cup\{z\})<A(f)\), contradicting maximality. This completes the double-attainment exclusion.

## 3. Consequences and scope

If \(X,Y\) share no physical bundle, each agent changes receipt between them. The maximal two-seat principle gives each agent an attaining allocation in \(\{X,Y\}\); the repeated-receipt alternative is unavailable. By the pigeonhole principle, two agents attain on the same allocation. Both their own bundles are absent from the other allocation, so the proposition applies if the old receipts are nonbare. In the unrestricted multiplicity proof, the singleton case is excluded separately before this proposition is used.

If instead a physical bundle is retained at the same owner between two different partitions, and both outside bundles on each side are absent from the other partition, the proposition says that the two outside agents must attain on opposite allocations. Indeed at least one attainment exists per moving agent. They cannot both attain on the same allocation, and if one attained on both it would coincide with an attainment of the other.

These arguments use positive distinct-subset prices only on a putative exact-two catalogue. The weak-price reduction chooses a sufficiently small positive distinct-subset perturbation preserving every old strict failed guard. Every new EFX map was then already fair at the old prices; the separate universal lower bound of two keeps the two labelled maps exactly. Thus which physical bundles occur is preserved, and all equalities or zero-valued deletions in the original market are respected. No attainment inequality at the perturbed prices is asserted to transfer back verbatim.

## 4. Concordance with the formal proof

File references below are relative to the package's `MinimumMultiplicity` source directory. Unless a different namespace is shown, the declarations are in `AllocationTheory.AllInventory`. The order follows the mathematical proof, not the source import order.

| Mathematical ingredient | Module and declaration |
|---|---|
| Literal partition, acceptance, admissibility, and two-seat potential | `AllocationTheory/AllInventoryExistence.lean`: `Full`, `Accepts`, `Admissible`, `potential`; `AllocationTheory/PotentialRestriction.lean`: `MaximalPotential`, `FloorAlternate` |
| Positive EFX receipts nonempty and physically distinct; relabelling of valuations and bundles | `AllocationTheory/TwoAllInventory.lean`: `nonempty_receipts`, `receipt_injective`, `fair_back`; `AllocationTheory/AllInventoryExistence.lean`: `full_reorder`, `fair_reordered` |
| Maximal two-seat principle, including the specific higher physical receipt when the maximum does not match | `AllocationTheory/PotentialRestriction.lean`: `maximal_priced_dichotomy`; `AllocationTheory/FloorTrimBridge.lean`: `trimmed_stock_exits`, applying `terminal_data` and `two_in_terminal_middle` |
| A floor-alternate on an old allocation really attains the maximum | `AllocationTheory/RowPotentialTools.lean`: `row_potential_ge_acceptable_pair`; `InventoryTheorem/DoubleShadow.lean`: `real_attainment` |
| Scalar maximin and preserving crossing | `AllocationTheory/TwoRowCompletion.lean`: `AllocationTheory.TwoRow.balance`; `AllocationTheory/CrossingScalar.lean`: `AllocationTheory.CrossingScalar.balance`, `exchangeStart`; `AllocationTheory/ManyCrossing.lean`: `AllocationTheory.ManyCrossing.divide_choose_of_paid_split` |
| All-three-above-floor rebalance; strict one-outsider and strict retained-receipt support | `AllocationTheory/AllInventoryExistence.lean`: `rebalance_above`, `repair_above`, `trim_expensive_piece`; `AllocationTheory/ShadowRigid.lean`: `outsider_two_high_cap`; `AllocationTheory/StableSeatAll.lean`: `strict_receipt` |
| Exact support by trimming and actual co-bundle containment; repeated designated receipt impossible when its owner changes receipts across the two allocations | `AllocationTheory/FloorTrimBridge.lean`: `trim_to_maximal_stock`, `trimmed_stock_exits`; `AllocationTheory/ExactCoseats.lean`: `expensive_exact_floor_displays_coseat`, `unique_bank_coseats`, `stable_seat_with_coseat_catalogue`; `AllocationTheory/MatchedMoving.lean`: `ExhaustivePair.no_repeat_zero` |
| Graph orientation, no reciprocal pair or directed cycle, and rigid third agent; only one missing physical bundle needed for cycle novelty | `InventoryTheorem/DoubleShadow.lean`: `unique_board_permutation`, `unique_board_reciprocal`, `unique_board_rigid`, `raw_two_attainers`; `AllocationTheory/RigidLeaf.lean`: `rigid_max_head_above_others` |
| No pure fork, with the third bundle allowed to recur | `AllocationTheory/RigidLeaf.lean`: `scalar_cut_excludes_rigid_whole`, `unique_rigid_leaf_forbids_raw`, `rigid_fork_leaf_low`; `InventoryTheorem/DoubleShadow.lean`: `no_double_pure_fork_with_unique_receipts` |
| Donation fee (2), funded rigid divide, and chooser shortage (3) | `AllocationTheory/RigidPath.lean`: `rigid_leaf_forces_donation_fee`, `rigid_path_no_triangle`; `AllocationTheory/CrossedBudget.lean`: `crossed_rigid_fee_from_donation` |
| Sender is at its exact quote (4) by either funded scalar division or cheapest donation | `AllocationTheory/ExactSender.lean`: `rigid_sender_bank_le_maximum`; `AllocationTheory/DoubleBoardWidth.lean`: `actual_double_path_cash` |
| Fresh sender and head inequalities (5) | `AllocationTheory/CrossedBudget.lean`: `fresh_raw_cut_forces_chooser_budget`; `AllocationTheory/CrossedLeafCash.lean`: `crossed_leaf_heads_dominate`. The formal path also checks `crossed_leaf_first_margin`, an alternative derivation of the particular \(t=q\) case used here. |
| Crossed budget (6), accepted rigid half of (7), and cheaper-atom substitution | `AllocationTheory/RigidCrossed.lean`: `rigid_crossed_c_budget`, `rigid_crossed_leaf_minimum`, `cheaper_replace_preserves_heads`; `AllocationTheory/RigidWidthBudget.lean`: `rigid_swap_paid_at_rigid`, `one_bank_crossing_paid_impossible` |
| Exact receiving quote (8) and actual two-good starting set (9) | `AllocationTheory/DoubleBoardWidth.lean`: `actual_double_path_cash`; `AllocationTheory/RigidWidthBudget.lean`: `rigid_swap_forces_leaf_rival_failure`; `AllocationTheory/RigidWidthAssembly.lean`: `actual_swap_forces_marked_pair_fee`; `InventoryTheorem/DoubleShadow.lean`: `double_path_maximal_shadow` |
| Arbitrarily large maximal affordable subset, two-attainer exclusion, and no-common pigeonhole | `InventoryTheorem/MaximalShadow.lean`: `maximal_shadow_impossible`; `InventoryTheorem/DoubleShadow.lean`: `two_unique_attainments_impossible`, `no_common_exact_pair_impossible` |
| Obtaining genuine matched row maxima in the general dispatcher; weak-price transfer preserving labelled maps | `PartitionGeometry/GenuineQuotePair.lean`: `InventoryTheorem.quote_pair_of_few`; `Stationary/NoUnmatched.lean`: `Unmatched.floor_represented_of_few`; `ValuationTools/FiniteRepricing.lean`: `ValuationTools.FiniteRepricing.pricing`, `inclusion`, `threshold_iff` |

The formal entry `two_unique_attainments_impossible` takes a `QuotePair`, an exhaustive pair of different allocations, a nonbare first allocation, and the two stated physical absence and attainment witnesses. The proof above uses only nonbareness of the two active receipts: it derives nonbareness of the rigid third receipt from (1). There is no upper bound on any bundle size: the terminal argument ranges over all subsets of \(Q\).
