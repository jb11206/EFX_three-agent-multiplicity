# Appending universally zero-valued goods

Given an old EFX owner map $X$, let $a(X)$ be the number of its
three bundles that no other agent strictly envies as a *whole*.
Append $t$ distinguishable goods, each worth zero to every agent.

The new number of EFX allocations is exactly

$$
\sum_{X\in\mathcal E(v)} a(X)^t,
$$

with the usual convention $0^0=1$.

**Proof.** Restrict any new EFX owner map to the old labels. Its old
deletion comparisons remain valid since every removed new label was
worth zero; the restriction is therefore EFX. Now fix an old EFX map.
Deleting an old good still produces precisely the old comparison, so
it cannot become a new failure. Deleting any new good owned by agent
$j$ leaves exactly the value of $j$'s old whole bundle for every other
agent. Hence a new good can be assigned to $j$ exactly when that old
bundle was unenvied by everyone. There are $a(X)$ choices for each
distinct new label, independently, giving the stated count.
