# Exact minimum multiplicity six for three independently bivalued additive rows


**Theorem.** For three agents and m≥2 goods, the minimum number of complete labelled EFX allocations is six when each row has at most two nonnegative item prices. The two levels may depend arbitrarily and independently on the row, need not have common ratios, need not induce the same order, and may include zero. The same sharp minimum holds if all prices are required to be positive. At m=1 the minimum is three.

**Convention and harmless reduction.** EFX requires payment after deleting any actual item from a rival packet, including zero-valued ones. For fixed m, adding a common sufficiently small positive epsilon to every item price in every row preserves all originally strict EFX failures (there are finitely many physical assignments and tests); thus every new fair allocation was already fair at the original weak prices. This leaves favourite sets and the at-most-two-level property intact. It suffices to prove the lower for positive prices. The favourite set of a constant row is all goods.

**Identical baseline lifting.** If the three rows can choose distinct favourites h_i, remove those three and then extend any old EFX allocation simply by giving h_i to i. An old rival deletion is paid because i gains at least as much as the price i assigns to j's extra h_j. When deleting h_j itself, compare to any old item k in that rival seat: the old deletion of k was paid, and the price of h_i is at least that of k. An empty old seat costs zero here. Restriction recovers the old allocation, so this is injective. This is the established favourite-peel argument; it works at arbitrary additive valuations.

**Base two, three, four.** For two goods assign both to different rows in six ways. For three goods assign each row a different singleton (six ways). For four goods, designate the row getting a pair. If its two rivals can be assigned distinct favourite singletons, then each such assignment works. When there is only one possible injective assignment of such favourites, both favourite sets are contained in those two actual labels: a third label could substitute for its row's selected favourite. Both goods of the remaining pair are low at both outside rows, so swapping the two actual singleton holders is fair as well (any good is worth at least each of the two remaining low goods). If each pair of rows has a distinct favourite assignment, this produces ≥2 for each of the 3 possible pair holders. If some pair of rows cannot take distinct favourite goods, their favourite sets are the same singleton h, dealt with next.

**First Hall obstruction, stronger reusable lemma.** Suppose A and B have a common favourite h and each assigns a constant price to every other good. Their h-to-low ratios can differ. The third row C can be completely arbitrary. For m=4 or 5, either A or B takes h bare. Make any balanced two-way partition of all regular goods (sizes 1|2 or 2|2). C chooses its preferred whole, and the other uniform row takes the remaining seat. That row pays the other seat's head because the sizes differ by at most one; h's head is zero. The bare h pays all regular heads (at most one ordinary item). There are three different physical divisions and two choices of h-holder.

For m≥6, normalise each A/B regular price to 1 and choose A to have the larger h price. Form any scalar three-way EFX partition at A; one exists by assigning goods in nonincreasing price to a least-total packet. All seats are nonempty (positive prices and m≥3). Let C choose its most valuable whole seat. Give the h-seat to A whenever C does not take it; B receives a regular-only seat. Whichever of the regular-only seats remain are distributed as needed. A is fair by scalar EFX, B has the same own price as in A's scalar test and discounts only h on the other seats, and C has the best whole. Permuting every physical regular good preserves the scalar EFX test, and each different unordered physical partition supplies a distinct labelled EFX map at the original arbitrary C. Write the distribution of N=m−1≥5 regular goods as a on h's seat and b,c ≥1 elsewhere. The two regular-only sizes differ by at most one. If a≥1, the number of such unordered partitions is N!/(a!b!c!(1+[b=c])) ≥ N(N−1)/2 ≥10, since a!b!c!≤(N−2)!. If a=0, the number is binom(N,floor(N/2))/(1+[N even]), at least 10 for N≥5. This proves ≥6 (indeed ≥10 at m≥6) in this Hall wing, independently of any all-inventory multiplicity result.

**Second Hall obstruction.** If there are no three distinct representatives and no two favourite sets equal the same singleton, Hall's theorem says the union of ALL favourite sets lies in two goods h,k. Every pair of rows therefore *can* choose distinct h,k as favourites. For m≥5, all N=m−2≥3 other items have identical prices in each row; normalise each regular price to 1. Let H_i≥1 be each row's high, let A be a row attaining H=min_i H_i, and let B,C choose distinct representatives h,k (their own true favourites). In a temporary scalar valuation the two distinguished goods h,k each cost H and regular goods cost 1. Start with h|k|empty, and place each successive unit in a least-total packet. The scalar partition remains EFX: deletion of the new unit restores an unenvied whole and deletion of an old item loses at least the added unit. The initially empty, ordinary-only seat becomes nonempty. The distinguished goods never enter the same packet.

Give A the ordinary-only packet, B its own favourite's packet, C its own favourite's packet. A's own price has stayed the same and any foreign head can only go down. At B or C, own price rises by H_i−H; every rival head contains at most one distinguished good, so it rises by at most that amount. This proves actual EFX. If all three packets contain ordinary units, permuting them supplies at least 6 different maps (a multinomial coefficient with three positive parts). If the units occupy just the ordinary-only seat and one distinguished seat, interchange the two ordinary supplements on the equal scalar distinguished seats, retaining h and k and their actual holders. Each disjoint population pattern gives ≥N≥3 different labelings. Thus one gets six again.

If all N units are in the ordinary-only seat, scalar EFX forces H≥N−1. For each of the three possible unit recipients let the other two choose their distinct, actual favourite singleton goods: their whole prices ≥N−1 pay the largest head of the N-unit seat. These are three distinct fair maps. If at least one potential unit recipient r prices either distinguished good at most N−1, start at r's pure-unit map and move any one of its N units onto that good. The residual N−1 at r pays both items of that enlarged pair on deletion; the other bare holder has its own global favourite, hence pays either item too, and the enlarged receiver improves. These N distinct split maps are separate from the initial three. Otherwise each row prices both distinguished goods >N−1, so all six assignments of two bare markers and the N-unit seat are EFX. Note that this second Hall lemma in fact only needs per-row regular prices uniform and an injective favourite choice for each pair of rows among the two designated goods, not identical valuations on those two goods within a row.

**Completion.** Use strong induction in m≥5. Distinct favourites lift the m−3 lower (m−3≥2); otherwise either Hall obstruction applies. This proves six for all m≥2. For sharpness give every row common price m+1 to each of two special goods and common price 1 to every other good. If the two specials ever share a packet, an outside row with no high good cannot pay its deletion head. If either special shares a packet with any ordinary item, the row without a high cannot pay after deleting that ordinary item. Exactly six remain: the two high goods are bare at different rows and all low goods go to the third. This positive sharp example also confirms that it is the entire bivalued class, not only its zero boundary, that has minimum six. For strictly binary examples use highs 1 and lows 0, same reasoning. Fixed m=1 gives exactly the three possible recipients.


**Optional independent cross-check.** Before finding the last analytic argument, the following exact ordinary Python sweep was run on the difficult two-distinguished-goods base tier. It is not needed in the proof. Adjacent possible high-premium thresholds are half-integers at worst, because comparisons involve at most two high labels and their ordinary-count terms are integers of magnitude ≤m. At threshold boundaries the weak EFX tests contain all maps from a nearby open cell. The three finite minima were six, on respectively 13,310, 21,970 and 33,750 complete open-cell profiles at m=5,6,7.
```python

# Finite Hall-defect base, no modules beyond Python stdlib.
from itertools import product,combinations_with_replacement
from functools import lru_cache

def verify(m):
    boards=list(product(range(3),repeat=m))
    @lru_cache(None)
    def row_bits(i,H,j):
        # All true prices have been multiplied by four:
        # low=4, high=4+(2*j+1), testing d=(2*j+1)/4.
        u=[4+(2*j+1)*((H>>g)&1) for g in range(m)]
        ok=0
        for p,X in enumerate(boards):
            v=[0,0,0]; least=[None,None,None]
            for a,x in zip(X,u):
                v[a]+=x
                least[a]=x if least[a] is None else min(least[a],x)
            if all(v[i]>=v[a]-(least[a] or 0) for a in range(3) if a!=i):
                ok |= 1<<p
        return ok
    low=len(boards); samples=0
    for A,B,C in combinations_with_replacement([1,2,3],3):
        F=[[row_bits(i,H,j) for j in range(2*m+1)] for i,H in enumerate([A,B,C])]
        for a,b,c in product(*F):
            low=min(low,(a&b&c).bit_count());samples+=1
    assert low==6
    return m,len(boards),samples,low
if __name__=='__main__':
    for m in [5,6,7]:print(*verify(m))

```
