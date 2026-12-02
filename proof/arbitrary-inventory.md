# The arbitrary-inventory theorem: proof guide

Fix three labelled agents and a finite set of \(m\ge4\) indivisible goods. A complete allocation is a function assigning every good to exactly one agent. At a valuation profile \(v\), write \(i(S)=\sum_{g\in S}v_i(g)\). Put
\[
H_i(S)=\max_{g\in S} i(S\setminus\{g\})
\]
for a nonempty bundle, and \(H_i(\varnothing)=0\). Since prices are nonnegative, the latter convention is equivalent to imposing no restriction from an empty competing bundle. A complete allocation \((X_i)_i\) is EFX if \(i(X_i)\ge H_i(X_j)\) for each \(i\ne j\).

**Theorem.** The minimum possible number of these allocations is three, over all nonnegative additive valuation profiles. In fact equality is attained by a strictly positive integer profile for every \(m\ge4\).

The [supporting lemma directory](lemmas.md) identifies the individual checked proofs used below. The [sharp construction](sharpness.md) proves attainment independently. The rest of the argument is the lower bound.

## 1. Reduction to two positive, subset-generic allocations

Use the [two-allocation lower bound](foundations.md) for three additive agents. If the theorem fails, there are exactly two EFX allocations \(X,Y\). Every other owner map has a strictly failed literal deletion test. There are only finitely many maps; choose a small perturbation keeping a selected failure for each excluded map, making item prices positive and all subset sums within each row distinct. No excluded map can enter, and the two-allocation bound forces both \(X,Y\) to survive.

At positive prices an empty owner would force every competing bundle to have at most one good, which is impossible here. An allocation with a singleton also forces a third by the singleton lemma. We may therefore assume both remaining allocations have only bundles of size at least two.

## 2. Actual maximal prices and reallocation

For a physical complete partition, an agent *accepts* a seat when the value of that seat covers the largest deletion value of every other seat. Define \(\beta_i\) by maximising the smaller \(i\)-price of two different seats which \(i\) accepts on a complete partition, subject to the remaining seat being accepted by at least one other agent. Call such a partition with its two specified seats admissible for \(i\).

The [reallocation rules](reallocation-rules.md) fix notation and describe the support tests. The following two uses of the maximum drive the case analysis.

* If a different agent accepts one seat, the two remaining whole values cannot both exceed \(\beta_i\). If both other agents accept their assigned seats and \(i\)'s new seat exceeds \(\beta_i\), \(i\) can be retained there.
* At equality, one works with the actual expensive old co-seats. The relevant test is physical containment, not equality of the prices of two invented bundles. Splitting the only possible expensive old receipt prevents the corresponding obstruction.

The [matched-maxima lemma](matched-maxima.md) says each row attains its actual maximum on one of \(X,Y\), through its own seat and an accepted alternate. Call that row *marked* on that board. A cycle of alternate acceptances on a board can be assigned simultaneously. If the two old partitions differ, any nonidentity such cycle immediately gives a third allocation.

## 3. Exhaustive geometry

There are two main cases: the unordered bundle partitions of \(X,Y\) agree, or they differ.

### Same unordered partition

The relative permutation is a transposition or a 3-cycle. For a transposition, the fixed owner has a matched maximum by Section 2; the [transposition lemma](lemmas.md#where-the-supporting-lemmas-are-proved) produces a third. For a 3-cycle, both boards give each agent one of its two acceptable seats. A third acceptable seat would create a third assignment to these same bundles. The [physical 3-cycle argument](same-partition.md) uses the genuine matched prices to force a common direction of preference, and then trades one cheapest good from each bundle around the cycle. The resulting allocation is new even as an unordered partition.

### Different unordered partitions

* If the partitions have no common whole bundle, the [double-path argument](double-path.md#immediate-scope) applies.
* If a common whole bundle changes owner, the [rotating-bundle argument](rotating.md) applies.
* Otherwise there is a single common whole bundle \(K\), which stays with its owner C. Two common bundles would force the third as their physical complement.

Write the exterior bundles at A and B in the two allocations as \(P,Q\) and \(S,T\). They are two cuts of the same exterior \(G\setminus K\). Their four pairwise intersections either are all nonempty or leave exactly one empty. If two cells were empty the two unordered cuts would agree.

If a diagonal cell is empty, by relabelling we may write the exterior cuts as \((P,S+D)\) and \((S,P+D)\) for disjoint \(P,S,D\), with \(D\ne\varnothing\). Deleting the same good in \(D\) from the opposite seat in the two boards forces both \(A(P)\ge A(S)\) and \(A(S)\ge A(P)\). This contradicts subset-genericity.

If an off-diagonal cell is empty, write the corresponding cuts as \((P,Q+D)\) and \((P+D,Q)\). For any \(U\subseteq D\), the cut \((P+U,Q+(D\setminus U))\) is EFX with \(K\) fixed. Each mover has a weakly larger own bundle and smaller rival than on its smaller-receipt old board; C can use the old board with the larger corresponding rival. When \(|D|\ge2\), this supplies a third allocation. If \(|D|=1\), the two moving owners' whole receipts are physically absent from the opposite board. The [double-path exclusion](double-path.md) makes their actual marks opposite, and the one-transfer lemma then applies.

Finally suppose all four exterior cells are nonempty. The two moving owners must again attain on opposite boards by the double-path exclusion. The fixed custodian may attain on one or both, and the old \(K\) has \(C(K)\ge\beta_C\). The [strict-custody argument](stationary-strict.md) treats \(C(K)>\beta_C\); the [exact-custody argument](stationary-exact.md) treats \(C(K)=\beta_C\), including the double mark. These cases exhaust the stationary crossed geometry.

In every case there is a third allocation, contradicting the assumed exact pair. The weak-price reduction preserves each labelled good and every literal deletion; the contradiction therefore holds at the original values, including zeros and ties.
