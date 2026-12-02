# Two assignments of one physical partition

## A width-free local two-row fact

If some row j gets receipt Q strictly above its genuine maximum b_j, and only one old valid allocation gives Q to j, any outsider EFX split of the complement paying each observer's own H(Q) lifts at j by the strict receipt cap. Here H_i(S) is the largest actual deletion head of S at i. If both outsiders can independently physically split the complement into two parts paying their own H(Q) whole-price threshold, there are two different such outsider allocations, impossible. Indeed in each divider direction the scalar maximin cut keeps that floor and is literal EFX: if the poorer side refuses an actual head, move exactly that deleted atom and both new bundle values in the divider’s row exceed the old minimum. Each other chooser pays its individual floor through half its total and likes its chosen side over the alternative. If both directions give the same output, the actual physical cuts coincide, and each row's scalar EFX holds in either orientation, so swapping the outputs is also valid. This is the width-free unique-high raw-shortfall law.

## Options and quotes on a same-partition 3-cycle

Write the old X as row i receiving physical P_i and Y as row i receiving physical P_{r i}, where r is a genuine 3-cycle and the three packets are disjoint nonempty. Under exactly two complete EFX maps, acceptance of physical seats at any row i on that fixed slate is **exactly** P_i and P_{r i}. Both are accepted because the two old allocations are fair. If row i also accepts P_{r² i}, give that seat to i, give its old P_i to r² i (it accepts its successor), and keep r i's own packet at r i. This is a third owner permutation on the slate.

All three rows move, so their actual maxima match old maps (an unmatched stock gives two completions repeating an actual receipt at that row). For each row b_i is therefore precisely min(i(P_i),i(P_{r i})): the matched stock has an old physical partition, grants its own and one acceptable alternate, and these are the only two acceptable physical seats. They have distinct prices at generic i. Define High(i) when i(P_{r i})>i(P_i). The relevant cap uses any full physical cut on the same original inventory, not necessarily one of these two partitions: no row sees two strict b_i-high wholes when an outsider accepts the third.

## The generic head-order lemma behind `native_head`

Consider an old slate with primary j holding its unique old Q strictly above b_j, row i holding M, and row t holding T. Suppose j(T)≥b_j, and t accepts M as well as its own T. Then H_i(M)<H_i(Q), provided M has at least two labels. Here uniqueness of Q is **at its actual j owner**, not global absence of the physical Q.

For if H_i(M)≥H_i(Q), let x be actual i-cheapest in M and form U=M−x and V=T+x. U is nonempty and pays H_i(Q). If V also pays this price, i independently raw divides M+T for outside bank Q, and t independently raw divides M|T because it accepts both against old Q. The local two-divider result would give two different whole fair outputs keeping j:Q, contradicting its uniqueness. If V does not pay H_i(Q), then i accepts U against Q,V (pays Q heads and V even whole). But at j its retained Q is strict, and T+x is strictly above b_j by j(T)≥b_j and positivity. The one-outsider strict cap prohibits both whole prices. This proves the lemma on every finite physical inventory. It is the mathematical body of the generic `coacceptor_head_domination` and `native_head` parameters.

## The two order directions enforce one global orientation

For any i write j=r i and t=r² i. If High(t), on Y the primary t holds P_i strictly above its true b_t; its old priced option P_t sits at j and pays b_t. Row i on Y holds P_j; row j on Y holds P_t and also accepts P_j on the physical slate. Apply the preceding lemma to obtain H_i(P_j)<H_i(P_i).

If not High(j), by genericity row j on X holds P_j strictly above b_j, with P_t at row t paying b_j as its other actual option. Row i owns P_i, and row t accepts P_i on the slate. The same local lemma gives the reversed H_i(P_i)<H_i(P_j). Hence High(t) entails High(j) around the cycle. Either all rows prefer their Y receipt or all prefer their X receipt. Interchanging the old boards and reversing r changes the latter into the former, so assume all High.

## Actual grain exchange makes a third

For each row i choose its own actual cheapest g_i∈P_i, so h_i=H_i(P_i)=i(P_i−g_i). By the already proved direction, H_i(P_{r i})<h_i. Combining this head inequality with the strict whole price i(P_{r i})>i(P_i) shows i(g_{r i})>i(g_i): the actual head P_{r i}−g_{r i} pays at most H_i(P_{r i}), regardless of how that label ranks at i.

There is also a backwards grain bound. If j=r i paid strictly more for g_i than g_j, swap just those two actual grains, leaving every other physical label in its old packet. Row i accepts: it improves its own actual grain and sees row j substitute a physically cheaper label as priced at i, so every actual rival-deletion head at j's new packet has a corresponding no-smaller old head (delete the received grain and compare the old removed one, or delete the same retained label). But at row j both its improved whole P_j−g_j+g_i and the unchanged P_{r j} are strictly above b_j (the former grows from an already paid old option, the latter is its preferred option); contradicted by i's accepted third seat. Therefore j(g_i)≤j(g_j) for every i. In particular row i prices predecessor's actual g_{r²i} at most its own g_i.

Now simultaneously exchange, giving row i the literal packet P_i−g_i+g_{r i}. All selected grains are physically distinct, and this is a complete partition. Row i's own grows. Its successor's rival substitutes g_{r i} by g_{r² i}, which is strictly cheaper at row i by the preceding inequalities, so literal successor heads cannot rise. For its predecessor P_{r² i}, the old whole was strictly below h_i: that seat was not acceptable; it can only fail some head of P_i or P_{r i}, whose maximum ≤h_i (it cannot be below one of its own heads). The predecessor's new whole is therefore at most i(P_{r² i})+i(g_i)<h_i+i(g_i)=i(P_i), so even its whole is paid. All three rows accept the rotated physical allocation. It is not X because each receives a different grain, and not Y because with all packets nonbare each row retains some actual label of its old P_i, disjoint from physical P_{r i}. Thus it is a third.

## Same-partition case split

The relative permutation of two distinct labelled allocations of one three-bundle partition is either a transposition (one fixed row) or a 3-cycle (none fixed). The nonbare 3-cycle is covered by the width-free hand argument above. For a nonbare transposition, the all-inventory matched-maxima theorem supplies the stationary row's actual matched maximum, and the [matched-transposition theorem](lemmas.md) applies. The singleton theorem covers both permutations whenever any bundle is bare. This closes every same-partition positive subset-generic exact-two candidate, and thus all original nonnegative exact-two same-partition profiles by the retained-map perturbation.

