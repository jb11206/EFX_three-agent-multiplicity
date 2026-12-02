# Sharpness for every number of goods

Let $m=k+4$, with core goods $g_0,g_1,g_2$, a marker $z$, and $k$ individually labelled extra goods. The following rows are additive.

| Agent | $g_0$ | $g_1$ | $g_2$ | $z$ | Each extra |
|---|---:|---:|---:|---:|---:|
| A | 3 | $3k+2$ | $3k+1$ | 0 | 3 |
| B | 1 | 3 | 2 | 0 | 0 |
| C | 2 | 1 | 3 | 0 | 0 |

Each of B and C must receive a core good. Otherwise its value is zero, and some other bundle contains two core goods, one of which is exposed by deleting the other. If A has no core good, its value is at most $3k$. Some outside bundle has at least two cores; a deletion there can leave $g_1$ or $g_2$, worth more than $3k$. Thus all three agents have one core good each.

Suppose A has $g_j$ for $j=1$ or $j=2$. It must have no other good: deleting such a good would expose $g_j$ to its native owner, whose own bundle is worth less in that row. In particular an outside agent $s$ has $z$. Its core must be either $g_s$ or $g_0$; otherwise deleting $z$ exposes the other outside agent's native favourite.

* If $s$ has $g_s$, the other outside agent has $g_0$. A's comparison after removing $z$ requires that A value $g_j$ at least as much as $g_s$. This is possible only if $j=1$ and $s=2$; then B would prefer the exposed $g_2$ to its own $g_0$.
* If $s$ has $g_0$, the same comparison implies it has fewer than $k$ extras, since $g_0$ and all extras together are worth $3k+3$ to A. For $k=0$ this is impossible; otherwise the other outside agent $t$ has an extra. That agent must hold $g_t$, since revealing $g_s$ by removing an extra would violate EFX at $s$. A's comparison after removing an extra at $t$ again forces $j=1,t=2$; then B still fails the comparison to the exposed $g_2$.

Hence A has $g_0$. An extra outside A would leave A with at most $3k$, while deleting the extra exposes a core worth more than $3k$, so every extra is with A. The two remaining cores cannot be exchanged: if $z$ is at an outside agent, removing it exposes the other outside agent's lost favourite. If $z$ is with A, the agent C with $g_1$ would prefer A's exposed $g_0$.

The three remaining allocations give A $g_0$ and all extras, give B $g_1$, give C $g_2$, and assign $z$ to any of the three agents. In all three, each agent strictly prefers its own bundle to either other bundle. This establishes the exact count.

## Positive, subset-generic witness

Index the goods by $0,\ldots,m-1$. Replace each integer item value $v_i(g_j)$ by $2^m v_i(g_j)+2^j$. Each row is strictly positive, and two different subsets have distinct sums by their residues modulo $2^m$. Any strict integer comparison before perturbation keeps its sign because the difference of the binary additions has absolute value less than $2^m$. In particular no failed literal EFX test becomes true, and all three strictly envy-free allocations remain EFX. Thus the sharp count also holds with positive and subset-generic valuations.
