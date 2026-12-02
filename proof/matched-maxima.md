# No genuinely unmatched maximum at three agents if there are only two complete EFX maps

This section shows that when the EFX set consists of two allocations, each agent attains its actual maximal price on one of them.

## Entrance and existing tools

Assume a positive subset-generic three-person counterprofile with exactly two full labelled EFX maps. This is the conservative refinement of a prospective weak counterexample; each refined fair allocation remains fair on the original. For a finite physical packet S put H_i(S)=max over its actually present goods x of i(S−x), with H_i(∅)=0. The value i(S) is additive. Select any person's true maximal two-seat potential, call them C, and suppose an ordered maximizing admissible market fails the four matching patterns. The original intact packets are L,K,R, C accepts both L and K, and the actual maximum is b=C(L)<C(K). The original unmatched-output theorem (`terminal_data`, `two_in_terminal_middle` in `EFXThreeNine/TerminalStock.lean`) provides **two distinct original EFX boards with C receiving exactly K**. Under exact two these are all fair boards.

For each other person i=A,B use their own actual cheapest R grain g_i, and write h_i=H_i(R)=i(R−g_i). The original strong mixed terminal entrance is

    max(i(L),i(K)) < h_i < H_i(L)+i(g_i).

The first inequalities are `TerminalData.overP`, `.overQ`, the second is the mixed two-outside invoice `Stock.mixed` (one true L deletion pays with g_i). In particular R and L are nonempty; indeed R has at least two goods. We use these established physical facts:

1. **One low row.** At least one outsider A has H_A(K+g_A)≤h_A. If neither does, at either divider a cheapest K grain y satisfies i(K−y+g_i)>h_i while i(R−g_i+y)>h_i. Both trial sides cross K and R. An i-scalar maximin crossing cut still pays all actual K/R heads from both sides; a violating transfer cannot destroy crossing since the shrunken side would lie in a true physical K/R head. Other chooser j has j(K)+j(R)>2h_j>2H_j(L), from its own high case. Both outsiders accept with C:L; because K is physically split, the exact-floor receipt law pays C. The only possible above-b old whole receipt at C is K, by strict support applied to each incumbent. This is the existing both-high exit. No common g is needed, nor is the stronger known fact that both outsiders must be low.
2. **One-reserve bank law.** Let U⊆L∪K be physically different from K. If H_i(U)≤h_i at both outsiders, and for **one** outsider j its residual (L∪K)−U plus g_j costs at least h_j, then there exists a full EFX allocation with C:U whenever C(U)>b. Proof: at that divider both true trial pieces R−g_j and ((L∪K)−U)+g_j pay its required head. If the other row's complement total funds twice its own required head, let that row choose its dearer side on a scalar-maximin EFX split. Otherwise give that other row its own R−g_i: its complement is cheaper than this receipt, while j receives at least its reserve (the donated g_i is no cheaper at j than j's own minimum) and pays the smaller rival heads. Either way C is strictly above b with two actual paid outsiders, so `strict_stable_seat` pays C.
3. **True two-seat cap.** At any row i's genuine maximal potential β_i, on *any* complete physical partition P,Q,E, if a different row accepts E, then min(i(P),i(Q))≤β_i. No acceptability of P or Q at i is required. This is the checked, inventory-uniform `AllInventory.strict_potential_cap` (`EFXThreeNine/FreshSeat.lean`), applied after relabelling i as designated row.

## The moving maximum is strictly below the full tail

Fix either outsider A. The two incumbents have different actual A receipts, because C has the same K in both and the third packet is the complement of the first two. Apply `maximal_priced_dichotomy` at A (`EFXThreeNine/PotentialRestriction.lean`, theorem lines 41–52). Its unmatched alternative would furnish two distinct fair boards with the same A receipt, contradicting the preceding exhaustiveness. Therefore there exists a real fair incumbent where A's own and a distinct alternate packet both cost A at least its true maximum β_A.

At either incumbent K costs A strictly less than h_A, hence less than A(R). The two other packets partition exactly L∪R. Their values sum to A(L)+A(R)<2A(R). Thus **no two distinct old packets can both cost A(R) or more**. We have proved β_A < A(R) for either mover. This step uses no identification of any particular exterior cut, let alone scalar or anchor uniqueness.

## Two complementary proposed banks

Choose the low outsider A from (1), and let p be an A-cheapest genuine L grain. Then A(L−p+g_A)>h_A and A(p)<A(g_A); the latter follows from A(L)<h_A. Every actual A-head of K+p costs at most H_A(K+g_A)≤h_A. If B also has H_B(K+p)≤h_B, take U=K+p in (2): A's single true reserve L−p+g_A suffices, C(U)>C(K)>b, and U≠K. This gives a third map.

Otherwise H_B(K+p)>h_B. Since B(K)<h_B, a true qualifying deletion must erase a K grain y. Thus (K−y)+p has whole B-price >h_B. Choose an inclusion-minimal physical subset T⊆K−y with B(T+p)>h_B. It is nonempty because B(p)≤B(L)<h_B. Write Q=K−T, so Q contains y. Deleting any T grain from T+p leaves a price ≤h_B by true minimality; deleting p exposes only T⊆K of price <h_B. Thus H_B(T+p)≤h_B. At A, T+p⊆K+p so its heads cost ≤h_A by positive monotonicity of literal heads. Another consequence, this time in **whole** value, is B(Q)<B(p), because B(T)+B(Q)=B(K)<h_B<B(T)+B(p).

Apply (2) to U=T+p. This bank differs physically from K. The single A-reserve L−p+Q+g_A still exceeds h_A. Hence C(T+p)≤b (or there is already a fresh fair map). As C(K)=C(T)+C(Q)>b, **C(Q)>C(p)**. Consequently M=(L−p)∪Q is strictly above b at C, and is distinct from K since the nonempty T is missing.

Use the single complete physical partition

    C: M=(L−p)+Q,             A: R,             B: T+p.

Row B owns strictly more than h_B and pays every actual R head. It buys even the whole M, since B(Q)<B(p) implies B(M)<B(L)<h_B. Therefore B genuinely accepts T+p. Now (3) at **A's actual maximum** gives min(A(M),A(R))≤β_A. We proved A(R)>β_A, so A(M)≤β_A<A(R): A buys M outright. A also pays all actual heads of T+p, which were bounded by h_A<A(R). Both outsiders now truly accept. C's bank M is strictly above b, so `strict_stable_seat` gives a fully EFX labelled map. C originally held K in both incumbents, whereas M≠K. Contradiction.


## Conclusion

The unmatched maximum is impossible. Therefore every row attains its two-seat maximum by an own and acceptable alternate seat on a complete EFX allocation.

