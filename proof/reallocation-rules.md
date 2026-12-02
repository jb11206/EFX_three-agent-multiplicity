# Reallocation rules used in the proof

For disjoint physical bundles the notation $P+Q$ means union. The
price $i(S)$ is always measured at the specified observer, not at
the owner of $S$. The deletion head $H_i(S)$ is the largest
$i(S-g)$ over actual goods $g\in S$; equivalently it is $i(S)$
minus the least item value in $S$. We set $H_i(\varnothing)=0$.
All terms in this note concern complete allocations unless a partial
two-agent split is explicitly mentioned.

## Monotonicity and two-agent division

If $D\subseteq E$, then $H_i(D)\le H_i(E)$. For nonempty $D$,
each deletion in $D$ can be compared with the same deletion in $E$.
Consequently a previously acceptable own bundle stays acceptable if it
only grows and each foreign bundle shrinks. Likewise, replacing one
good of a rival bundle by a weakly cheaper good cannot increase its
largest deletion value: compare either the deletion of the new good
with the deletion of the removed good, or a deletion of the same
retained good in both versions.

**Scalar maximin cut.** To divide a set $D$ into two bundles for row
$i$, choose a cut that maximises the smaller whole value at $i$. A
maximising cut is EFX at $i$ in either orientation. In fact, if the
lower-valued bundle costs $x$ and deleting $g$ from the higher-valued
bundle leaves value greater than $x$, then $g$ has positive value
whenever the original profile is positive. Moving $g$ to the lower
side makes both values greater than $x$, contradicting maximality.
The proof here uses this argument on the positive refinement. A
different agent chooses their higher-valued side and so accepts it.

**Two funded directions.** Suppose a fixed third bundle must be paid
for after each literal deletion. If each outside agent can cut its
complement into two bundles worth at least the corresponding deletion
head, either outside agent can serve as divider. The divider uses a
scalar maximin cut. The other chooser can pay the fixed bundle because
their total exterior value is at least twice their required floor.
There are at least two different assignments to the outsiders:
if the two divider procedures return the same allocation, they used
the same physical cut, and both agents also accept it in the other
orientation. In applications the fixed owner accepts by either strict
or exact support below.

## Acceptable seats and cycles

An agent accepts a bundle on an unordered partition if its whole value
covers the deletion head of every bundle of the partition. Including
the bundle itself in this test makes no difference at nonnegative
prices. This notion does not depend on which agents currently hold the
bundles. A directed cycle of acceptable alternate owners can therefore
be reassigned, keeping the other agents fixed. We call an agent
*rigid* on a complete EFX allocation if it accepts none of the other
bundles. At positive prices a rigid agent's own deletion head exceeds
both other whole values: otherwise the larger other whole value would
cover all heads, including its own head in the incumbent allocation.

## Maximum and support

For each row $i$, an admissible partition has two different seats
that $i$ accepts, and at least one of the two other rows accepts the
third. Its $i$-potential is the lesser of the two designated whole
prices at $i$. Write $\beta_i$ for the maximal such potential.

The maximal-potential argument supplies the following support rules.

1. **One accepting outsider.** If an outsider accepts one bundle of a
   partition, the two other whole prices at $i$ cannot both strictly
   exceed $\beta_i$.
2. **Strict support.** If both outsiders accept their own bundles and
   $i$'s new own bundle is strictly above $\beta_i$, the new
   allocation is EFX. Indeed, use rule 1 with each outsider in turn:
   both rival whole prices are at most $\beta_i$ at $i$.
3. **Exact support.** This has a physical containment condition. For
   an own bundle at the exact maximum, a failure against a rival
   yields an old EFX whole bundle above the maximum inside that rival.
   Thus if both outsiders accept and no potentially expensive old
   receipt is contained in either rival, the proposed allocation is
   EFX. In the exact-two reduction every maximising admissible stock
   admits an acceptability matching. This gives a local version:
   catalogue the expensive co-seats on **every** old partition
   containing the exact packet as a whole, regardless of its owner.
   A unique old owner does not imply a unique physical partition.
   The [crossed stationary arguments](stationary-exact.md) describe
   where to use the global or local version.

A row is marked on an old allocation if it attains its maximum using
its own bundle and some acceptable alternate on that partition. In
the exact-two reduction every row has such a mark by the
[matched-maxima argument](matched-maxima.md). In the case of different
unordered partitions the acceptance graph of either allocation has
no nonidentity directed cycle, since that would produce a third
allocation with that same partition.
