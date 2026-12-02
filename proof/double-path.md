# A maximal affordable shadow rules out the double-attaining pure path

This section excludes two different physical partitions whenever the two marked owners on one board both hold receipts absent from the other board. The third receipt may repeat.

## Physical theorem and actual entrance

For positive subset-generic additive prices on any finite inventory
of at least four goods, assume exactly two distinct complete labelled
literal EFX maps X,Y with different whole physical partitions. Suppose
two rows attain their true two-seat maxima on the same board X, and
each of these two rows' whole physical X receipts appears nowhere
on Y. This is impossible. The third whole X receipt **may** appear
on Y, with the same or a new owner.

Indeed both marked rows are flexible on X. A directed nonidentity
cycle of its acceptance graph would give a third complete EFX map
(by assigning each such row its declared acceptable receipt), and
cannot be Y because the physical partitions differ. Thus the third
row is rigid; rename the two active rows so that A does not accept
B's receipt. They then satisfy the actual width-free double-path
cash theorem `actual_double_path_cash`, whose precise assumptions
are in the 3×9 integration's `DoubleBoardWidth.lean`. It expressly
requires only the two active physical receipts absent from the other
board, not the physical uniqueness of its rigid parcel.

Write X=(A:F,B:P,C:Q), with path B→A→C and C rigid; f is an
actual A-cheapest F atom, (G=F−f), and (h=H_A(F)=A(G)).
Every physical one-good deletion is represented; (H_i) is the
largest actual deletion price, including deletions of cheap
labels, never the whole set unless separately paid. The inputs needed:

- The true maxima are (b_A=A(Q)<A(F)) and (b_B=B(P)<B(F)).
  We have (H_A(Q)<h≤b_A) and (A(P)+A(Q)<2h).
- For q the actual C-cheapest Q label, crossed rigidity gives
  (C(G)+C(q)≤H_C(Q)), and (C(F),C(P)<H_C(Q)).
- For p the actual C-cheapest P label, the literal rigid donation
  fee is (H_C(Q)<C(P−p)+C(q)). Otherwise in the full trial
  A:F,B:P+q,C:Q−q, B gains and the other rival shrinks; C:Q−q
  pays all actual P+q heads (the deletion of q leaves P, and
  the rest cost at most (H_C(P)+C(q))) and all F heads.
  A retains its above-floor F and lifts. This is not X
  (q moves), and cannot be Y (it displays the physical F).
- There are actual distinct q,d in Q with (A(q)+A(d)<A(f)).
  This is the actual swapped-F failing-head witness of
  `rigid_swap_forces_leaf_rival_failure` and
  `actual_swap_forces_marked_pair_fee`, in the proof of
  `crossed_rigid_width_four` (`RigidWidthAssembly.lean`).
  Explicitly (A(G+q)>b_A) by (H_A(Q)<h) and
  (A(P)<h) by the total deficit, so the former theorem
  applies to the actual q/f crossed swap with the physical
  P reserve. The supposed leaf guard there can fail only
  at an actual head of (Q−q+f). Deleting f exposes only
  (Q−q), whose A price lies below (h<A(G+q)).
  Thus the expensive head deletes an actual (d∈Q−q);
  it costs more than (A(G+q)>A(Q)), which gives the claim.

The **actual strict cap** used below has two equivalent useful
forms. If a third outsider accepts one packet of a full physical
cut, a fixed primary cannot price both remaining whole packets
strictly above her genuine maximum. If the two other rows
accept and a primary's assigned receipt costs strictly above
its genuine maximum, that primary accepts too. No artificial
price bounds or assumed absence of repeated receipts are used.

## The maximal-shadow contradiction

Take an inclusion-maximal physical (R⊆Q) with (|R|≥2)
and (A(R)<A(f)). The actual q,d witness above ensures
existence. It is not all of Q: (A(Q)≥h≥A(f)), since F
is nonbare. Choose t an actual C-cheapest member of R,
and set (D=R−t), (Z=Q−R). Both D and Z are nonempty.
Consider the full physical cut

    U=G+t,    V=P+D,    W=Z+f.

Its outer whole packets U and W both cost strictly above
b_A: for U use (A(Q−t)≤H_A(Q)<h); for W use
(A(R)<A(f)). Thus **neither B nor C can accept V** by
A's one-outsider strict cap.

At C, the prospective middle receipt V nevertheless pays
the entire U: the two rigid inequalities give
(C(G)≤H_C(Q)-C(q)<C(P−p)<C(P)), and
(C(t)≤C(D)) since D is nonempty and t C-cheapest in R.
It also pays the W head deleting f, namely Z:
(C(Z)≤H_C(Q)<C(P−p)+C(q)<C(P)+C(D)), using
(C(D)≥C(q)). Hence its forced refusal is an actual
mixed (f+Z-z_C) head, with (z_C∈Z). In particular
(C(W)>C(V)), so **C actually accepts W** on the
same cut, paying both other whole parcels U and V.
This change of viewpoint is the key.

With C accepting W and A's U strict above b_A, the A
one-outsider cap bounds (A(V)≤b_A). Therefore A with
U pays V even whole. Also (B(V)=B(P)+B(D)>b_B).
If A accepted U, then both other rows would accept
and the B strict cap would make B accept V, which was
already ruled out by the two A-high outer parcels.
So A with U must refuse a literal W head. Deleting f
cannot be that head because (A(Z)≤H_A(Q)<h). Thus
an actual z∈Z satisfies

    h + A(t) = A(U) < A(f) + A(Q) − A(R) − A(z).

Writing (delta=b_A-h) gives
(A(R+z)<A(f)+delta-A(t)<A(f)), since
(A(t)=b_A-A(Q−t)>delta). This contradicts the
inclusion-maximal choice of the physical R. Equivalently,
successively enlarge the real set R until it would be
all of Q, which cannot fit the A budget. Nothing is
discarded from the inventory along any trial cut.

The only place outcomes must be distinguished from actual
incumbents is the *old* crossed input (there F,P physically
unique are enough). The maximal-shadow contradiction itself
does not propose an allegedly new fair cut which might
coincide with Y; it clashes directly with the true caps.
It does not use a co-seat catalogue, C's own matched maximum,
the absence of Q from Y, or any finite case split.

## Immediate scope

- **No common packet:** every row moves, so every true
  maximum is matched (an unmatched one yields two maps with
  the same designated receipt). Assign each of the three
  row's attainments to one of X,Y. Some board has two.
  Both its active receipts are physically unique, so the
  present argument rules out the entire no-common sector.
- **Distinct partitions, one common physical packet held
  by the rigid third row on the double-marked board:** again
  both active receipts are unique across the boards, so the
  whole sector closes, whether the common rigid packet
  subsequently rotates or stays at the same owner.
- **Stationary packet:** the two moving outsiders' maxima
  must attain on opposite incumbent boards; if they both
  attained together, they would be the active unique receipts
  of the preceding bullet. Since each moving row has at least
  one attainment, neither can attain on both boards in a
  surviving stationary pair.
- These statements lift to original weak nonnegative prices
  on alleged exact-two profiles by finite positive subset-
  generic repricing that preserves all strict failures. The
  independent at-least-two theorem retains the same two
  labelled maps, so physical absence/identity persists.
  The existence of numeric attainment after repricing is
  part of the proof entrance, not a claim that original
  price ties transfer any old numeric marks unchanged.
- Common-packet pairs for which the shared whole packet sits
  at an active row on every available double-marked board, and
  stationary cases with the two exterior marks on opposite
  boards, are not settled by this argument.

