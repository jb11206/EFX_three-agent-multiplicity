# Complete arbitrary-inventory exclusion of a rotating common physical packet

**Proposition.**
Let three agents have arbitrary finite nonnegative additive valuations
and literal EFX (delete EVERY actual rival good, including zero-valued
goods). Suppose two labelled complete EFX maps X,Y induce DIFFERENT
unordered physical partitions and some identical physical nonempty
packet K occurs at DIFFERENT owners in X and Y. Then the original
profile has at least three distinctly labelled complete EFX maps.
There is no rank, parity, price, width, or native rigidity hypothesis.

## Weak and actual-matched normal-form entrance

Assume exactly those two maps EFX. If either has any singleton, use
the singleton lemma in the foundations.
If an empty receipt occurs at original weak prices, it too cannot be a
hypothetical exact-two incumbent: make a tiny strictly positive price
admixture in all rows while keeping every original nonincumbent's
failed literal head. Universal lower2 then preserves BOTH old maps, but
an empty seat at a positive-price 3-agent market with m≥3 forces each
nonempty rival to be a singleton, so the inventory would have ≤2 goods.
At m=0 there is no nonempty K. At m=1,2,3 every assignment giving the goods distinct owners passes.
There are three such maps at m=1 and six at either m=2 or m=3, so the
conclusion holds outright.
The setting of interest is m≥4. We may suppose every original packet
nonbare and no empty seats, and refine to positive subset-generic.
Every failed original outsider owner map remains failed by openness;
universal lower2 keeps X and Y. This proof works regardless of whether
an initially weak flexible grant survives refinement.

Relabel the real holders as A,B and the remaining row as C:

                 X=(K,L,R),    Y=(L′,K,R′).

**Every row changes its OWN physical receipt already before any
crossing/rigidity claim.** A and B have K once and cannot have it in
their other seat (complete occupied packets are disjoint); if R=R′
then by conservation L=L′, so the unordered partitions would be the
same, contrary to hypothesis.

For each row put it in first position and apply ordinary all-inventory
`PotentialRestriction.maximal_priced_dichotomy`. The genuine maximizer
is either matched, with an actual FloorAlternate on a complete EFX
board, or the terminal yields TWO distinct original-label EFX maps
with one common own receipt in that row. The terminal would be X,Y by
exact2 and contradict current own-receipt change. Thus all three actual
matched quotes and their complete-board witnesses assemble a true
`QuotePair` (each marked EFX board is necessarily X or Y). If a row
has K on one board and accepts a different alternate, its quote stays
the maximum of the same original full admissible cuts, not an arbitrary
min of prices detached from the theorem.

`RotationNoCross.rotating_noncrossing_impossible` now forces all four
actual exterior intersections nonempty. Write D=L∩L′, S=L∩R′,
T=R∩L′, W=R∩R′. `RotationFourSides.rotating_at_least_one_rigid`
then guarantees at least one rigid NATIVE K holder on its own board;
this ingredient is entirely width-free and takes only true QuotePair,
different physical partitions, and the physical K equality. (A row
is rigid at a board iff it accepts no other actual seat on that board.)
Neither rigidity nor crossing needs to be assumed for this theorem.
Exactly one of sole and twin rigidity now holds. Interchanging X/Y
and A/B is allowed; physical labels never change or collapse.

## Sole-rigid case: B's actual maximum Y head and one-or-two floors

Orient so A is sole rigid, B flexible. The checked
`RotationSoleBudget.rotation_left_sole_budget` plus `_raw_deficit` give

    A(K)>α,   C(K)<β=C(R)<C(L),   C(N)>2β   (N=M−K).

Here β is C's true matched quote, and C's old L|R funds both sides
at the actual maximum head H_C(K). The same source gives C rigid on Y
and `H_C(R′)≤β`: every actual deletion inside its own R′ is fresh (R
is not contained in R′, due T≠∅), so use `fresh_own_head_below_row_potential`
(the `ub` in the checked sole status proof). At B, use the generic
`rotation_left_sole_own_heads_below_third` to obtain

                     H_B(R′)>H_B(K).

Select a real cheapest t∈R′ at B, and form P=R′−t, Q=L′+t. These
are two actual nonempty sides of N. `B(P)=H_B(R′)>H_B(K)` and
`C(P)≤H_C(R′)≤β` even though t isn't selected at C.

- If B(Q)≥H_B(K), use `ChartDoubleFloor.strict_bank_double_floor`
  with strict A:K, B's P|Q raw floor and C's true old L|R floor.
  This source obtains two DISTINCT EFX maps at the same A:K by
  running opposite actual floor-preserving divider/chooser cuts;
  if they coincide, each row was actually eligible for both sides on
  that same cut, so swap the two outsiders to distinguish. At most
  one of X,Y has A:K, contradiction. Equality is included in this branch.
- If B(Q)<H_B(K), use A:K, B:P, C:Q. B pays the K head and the
  WHOLE Q, since B(P)>H_B(K)>B(Q). C has C(Q)=C(N)−C(P)>β and
  pays both other WHOLES at C, since C(K)<β and C(P)≤β. The checked
  strict true A cap pays A. This is not Y (Y has B:K) or X (Q
  contains an actual label of D⊆L, while old C:R is disjoint from L).

This completes the sole case at all inventory sizes. No minimum order
or cardinality of R′ beyond nonbare was used.

## Twin-rigid case: one actual cheapest B label, literal cap at A

Choose the board where C attains, exchanging both boards and A/B as
needed; the twin statuses persist. Then the checked
`RotationTwinForward.twin_forward_head` (at C's actual attaining board,
with the chosen physical B-cheapest K atom as its `u`) gives

                      H_B(L)>H_B(K).

At B its genuine native rigidity at Y gives
`H_B(K)>max(B(L′),B(R′))≥B(N)/2`, since those two packets partition
physical N. This is `rigid_max_head_above_others`, not just the old
EFX condition at B. Choose u the actual B-cheapest label in L.
Propose the full physical third

                       A:K,  B:L−u,  C:R+u.

B owns `H_B(L)>H_B(K)` and `H_B(L)>B(N)/2`, so B pays even the
WHOLE complementary price B(R+u)=B(N)−H_B(L), plus all actual K
heads. C only gains a real atom relative to X, the actual L opponent
shrinks, K stays: C pays every literal head. Positivity is not used to
replace whole with head; nonnegative monotonicity justifies each.

At A, its genuine native K price is at least its matched quote α:
`rotating_rigid_holder_quote` gives α=min(A(K),A(L′)). If strict,
the true strict price cap finishes. If exact, the **only potentially
expensive actual old co-seat** of physical K is L′. Explain: by A's
native rigidity on X its actual K head exceeds BOTH whole A(L),A(R).
By A's original EFX on Y, A(L′)≥H_A(K); since A(L′)+A(R′)=A(L)+A(R),
we also get A(R′)<H_A(K). Thus L,R,R′ below A(K)=α. All genuine
K co-seats arise on X or Y by actual exhaustiveness, and a repeated
A own receipt across two fair maps is impossible since that row moved.
These are exactly the premises of checked
`ProperCoseats.literal_stable_seat_with_proper_coseat_catalogue`.

Neither new outsider contains L′. The shortened L−u contains no
T=R∩L′ label, with T nonempty. R+u contains L′ only if D=L∩L′={u};
but then `H_B(L)=B(L−u)=B(S)≤B(R′)<H_B(K)` by B's rigid Y,
contradicting `H_B(L)>H_B(K)`. Hence stronger full noncontainment
holds, so in particular neither actual rival PROPERLY contains the
only potential expensive co-seat. Exact cap pays A at equality.

X did not move u and Y has B:K. Thus this is a genuinely new complete
labelled original-price EFX map, contradiction. This completes the
entire arbitrary-inventory rotating common-packet case.

