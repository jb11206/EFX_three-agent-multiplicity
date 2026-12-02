# Add one good: exponentially many true labelled allocations can collapse to exactly three
The example uses strictly positive, subset-generic valuations. Use the known exact-three sharp family at final size m≥5: let t=2^m,k=m−4, price of physical label g in row i be c_i(g)t+2^g with c_A=(3,3m−10,3m−11,0,3,…,3), c_B=(1,3,2,0,…), c_C=(2,1,3,0,…). Delete the single good 1 while keeping the other prices literally unchanged. The new exact count on m-1 goods is
N=2+2^(k+1)−binom(k,k/2) when k even,
N=2+2^(k+1)−2binom(k−1,(k+1)/2) when k odd (out-of-range binomial=0). Reinsert good 1: the known sharp profile has exactly THREE. Append any one further good, at arbitrary nonnegative bids: at least EIGHT, by the separate exact-one-price-extension lower bound for this same family. Thus this is an exponential→3→at least 8 sequence of genuine individual physical additions on positive old data. Exact 3⇒8 reverse sharpness/open-neighbourhood results were separately checked. This is a concrete obstruction to any argument preserving a constant fraction of old maps.

Predecessor proof. Only markers 0 and 2 remain. At B,C all remaining 'tail' goods (3..m−1) together are worth t−8, below either marker. Moreover, at both B,C the price of 2 exceeds price(0)+price(whole tail): the gap of the marker prices is t+3. Any outsider (B or C) assigned no marker thus forces each marker to be bare, since removing another good would leave an unaffordable head. A holding both markers is impossible. If A takes either marker, one outsider lacks both, so the two markers are bare and all tail lies at that outsider. A cannot hold 0 in this case: removing label 3 from tail leaves ≥3kt+16>3t+1. A can hold 2: price (3k+1)t+4 exceeds every tail deletion head (tail total 3kt+t−8); the marker 0 holder buys the entire tail, and the last outsider sees both markers bare. Exactly two maps of this type.
If A takes neither marker they must be separated, else a markerless outsider sees the dearer marker after deleting its packet mate. The group containing 2 must be bare, as the 0-holder cannot buy 2 even if it owns the entire tail. Conversely for either orientation of B,C the 0-holder pays all the tail and sees bare 2; the 2-holder pays all of 0+tail. Thus the only test remaining is A against the literal heads of 0+tail-outside-A.

Write S for A's selected elements out of the k labels 4…m−1 and a=|S|, T for complement. If A also holds 3, the most expensive deletion from 0+T deletes 0. The core sizes compare 3a vs 3(k−a), so a>k−a wins; when equal the binary sums compare with +8 on A and the highest bit determines it. Thus A qualifies for precisely half the subsets (complement involution), 2^(k−1). If instead the 0-holder also holds 3, the worst deletion erases 3, and cores compare 3a vs 3(k−a+1). A wins iff a>k−a+1 or a=k−a+1 and the highest tail item lies in S; all signs are strict as the disjoint binary residuals differ, and total binary weights <t. For k=2d the count in this second branch is (2^k−binom(k,d))/2; for k=2d+1 it is 2^(k−1)−binom(k−1,d+1). Multiply the two branch counts by BOTH B/C orientations, add the two A:2 maps to obtain the stated formulas. This proof is elementary and all-m; no new formalisation of the predecessor count is asserted here.

Independently useful old-common-order illustration: begin with L even ordinary unit goods and one larger good D=L+1 in all rows. D bare, units split evenly: exactly 3 binom(L,L/2). Add one h priced (1/2,3L,3L); h bare at one of the two dear bidders, ordinary residue D bare vs all L units. Exactly four. Positivity and strictly positive slack throughout all true guards show this persists under generic small perturbations (ties do not need to be preserved). Unlike the sharp-three example, in this version ORIGINAL rows are exactly identical; the sharp-four single-exception theorem precludes a drop all the way to three in that class.

Standalone stdlib literal check of illustrative sizes (the all-m proof is above):

```python
from itertools import product
from math import comb

def rows(m):
    t=1<<m
    cores=[[3,3*m-10,3*m-11,0]+[3]*(m-4),[1,3,2]+[0]*(m-3),[2,1,3]+[0]*(m-3)]
    return [[t*c+(1<<g) for g,c in enumerate(row)] for row in cores]

def owners(v):
    n=len(v[0])
    for O in product(range(3),repeat=n):
        s=[[sum(x for x,j in zip(row,O) if j==b) for b in range(3)] for row in v]
        if all(s[i][i]>=s[i][b]-v[i][g] for i in range(3) for g,b in enumerate(O) if b!=i):
            yield O

def predicted(m):
    k=m-4
    if k%2: return 2+2**(k+1)-2*comb(k-1,(k+1)//2)
    return 2+2**(k+1)-comb(k,k//2)

if __name__=='__main__':
    for m in range(5,11):
        w=rows(m)
        before=sum(1 for _ in owners([r[:1]+r[2:] for r in w]))
        after=sum(1 for _ in owners(w))
        assert (before,after)==(predicted(m),3)
        print(m,before,after)

```
