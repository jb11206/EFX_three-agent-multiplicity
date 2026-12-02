# The arbitrary appended good has exact minimum eight throughout an open set of old markets, in every inventory m ≥ 5

The argument combines a hand analysis with an exact finite certificate. The attached calculation uses only integer comparisons.

**Theorem.** Start at any of the displayed sharp m-old positive integer profiles (m ≥ 5) and independently perturb all old prices at every observer, with the sum of absolute changes in each row strictly below one half. The resulting market still has exactly three old complete labelled EFX maps. Over all arbitrary nonnegative prices of one new item, the exact minimum count becomes EIGHT. This is a full-dimensional old-valuation neighbourhood for every m, not just row rescalings. It is not a theorem about all old three-map markets.

Every old literal comparison is a difference of two subset sums, so its change in a row is bounded by the stated norm; distinct old subset sums differ by at least one. Hence the old assignments, head maxima, and static packet grants remain unchanged. The earlier uniform upper witness (new prices 1/2,1/2,39/2) is unchanged too: at that witness all guards depend on an integer or half-integer old subset difference. A nonzero margin has absolute value ≥1/2. If a comparison ties, x's row contribution is zero and equality of old subset sums implies physically identical subsets, so that comparison is identically equal. Consequently this fixed witness still has exactly eight maps.

The robust lower is subtler: accidental equality of differences of subset sums can split. A menu whose eight-cover was proved only at the unperturbed sharp profile is NOT enough for this step. This independent standalone checker uses extra physical owner choices. Per row pool equal integer event values in the exact new-price half-orthants, maintaining the actual signed physical coefficient vectors. Distinct event pools cannot interleave under row L1 change <1/2. If a pool has only up-events (respectively down), the side before (after) all of them is worst and was checked. If both directions meet at one identical physical signed form, that wall never splits. At any remaining mixed pool, test one ADDITIONAL worst central layer discarding every entering and every exiting market simultaneously, even combinations that cannot actually be lost. In three dimensions choose these conservative layers independently, hence every point at perturbed prices is covered by at least the certified floor. Boundaries are safe since grants are closed. The bulk between positions 6 and m−4 always has its physical minimum at good 6 under the perturbations. The second bulk bin, when nonempty, is a single formal variable for its total, not a cheap new item.

Python program below ran without filesystem writes and without dependencies besides the standard library. All m=5,…,23, plus the single symbolic branch for all m≥24, passed with minimum 8 in the robust subcoverage. Infinite tail: 108 physical maps, 84×84×82 layers. In that branch every order test proves a sign inequality for an exponentially scaled affine form, not extrapolated samples. Extra forms are retained as physical positive/negative 11-bit packet-incidence masks, so accidental old-price equality is not treated as structural. The standalone upper checker in the previous note remains valid by the margin argument above.

```python
# Verify ≥8 for every unrestricted new price in the displayed sharp family;
# exact integer arithmetic, seven finite rows plus a symbolic infinite tail.
from itertools import product
from bisect import bisect_left
import json
MENU={"5":"101220 201210 101200 201200 001220 001210 101210 201220 100222 102200 201100 120220 120210 211020 100212 120201 021210 011220 021200 021201 221010 011202 001212 001221 021221 011222 021212 211000 221000 210120 201001 110220 120211 221020 110212 120200 011212 220121 100202 110200 210110","6":"2012100 2012000 1012200 1012000 1012100 0012200 0012100 2012200 2011000 1102202 1022000 1102220 2210001 1202201 1202210 0212201 0212001 0212210 0112002 0112220 0212120 0212100 2210100 2210010 2110100 2110200 2110000 1202002 1202020 1202200 0112122 0112212 0212112 2210102 2210220 1102112 0112200 0112000 2010101 2101001 2010110 1102201 1202111 0112221","7":"20120000 20121000 10120000 10122000 10121000 20122000 00122000 00121000 22101001 22100001 20110000 11022002 21101002 02120001 01120002 02120021 10220000 11020002 12020001 01120022 21100001 21100010 01121220 01121022 12020002 12022020 12022200 21100100 21101000 21100000 02122211 02122121 01122000 02121000 01120000 22101022 11021112 22102202 22100021 12021111 11022011 12022002 11022021 11020022 12020020","8":"201200000 201210000 101200000 101220000 101210000 201220000 001220000 001210000 221010001 221000001 201100000 110220022 021200001 021220011 011200022 021200011 110200022 102200000 120200021 110220202 110222002 011210022 211000001 011220012 120200002 120200022 211010001 211010010 211000010 211010100 120200202 120202002 120220002 120200220 011220000 011200000 021210000 221010222 110211112 221022022 221010021 221010012 120211111 110220111 021200211 021200121 211011000 211000100 110220211 120202020","9":"2012000000 2012100000 1012200000 1012000000 1012100000 2012200000 0012200000 0012100000 2210100011 2210000011 2210100001 2210000001 2011000000 1102200022 1202000021 1102000022 1022000000 0212000021 0212200011 0212000011 0212000211 0112000022 0212000121 0112100022 0112200012 2110000001 2110000011 2110000101 1202000002 1202000022 1202000202 1202002002 1202020002 1202200002 0112200000 0112000000 0212100000 0212000000 2110001001 2110010001 2110100001 1102111112 2210102222 1102111121 2210100021 2210100212 1102200021 1102000021 2210220222 1202111111 1202220002 2110000110"}


# Standalone robustness verifier. m=0 denotes every m>=24, not a sample.
from collections import defaultdict
from functools import lru_cache
EXTRA={6:"0012112 1002122 1002212 1102121 2201212 2201221 2210120",7:"01120122 01120222 22102022",8:"221020222",9:"2210202222"}
def proof(m):
 N=m or 24;k=min(N,9);S=1<<N;Z=(0,0)
 def ev(f):return (f[0]*N+f[1])*S+f[2]
 def sub(f,g):return tuple(x-y for x,y in zip(f,g))
 def cmp(f,g):
  d=sub(g,f);v=ev(d)
  if not m:
   if v==0:assert d==(0,0,0)
   else:
    a,b,c=(d if v>0 else tuple(-z for z in d))
    assert a>=0 and a*24+b>=0 and (a*24+b)*(1<<24)+c>0
  return (v>0)-(v<0)
 def unit(i,j):
  if j==9:return (0,8*(3 if i==0 else 0),512)
  if j==10:
   c=3 if not i else 0
   return (8*c,1-80*c,-1024)
  if j<4:
   a,b=[[(0,3),(3,-10),(3,-11),(0,0)],[(0,1),(0,3),(0,2),(0,0)],[(0,2),(0,1),(0,3),(0,0)]][i][j]
  else:a,b=0,(3 if not i else 0)
  return (8*a,8*b,8*(1<<j)) if k<9 or j<6 else (8*a,8*b+(1<<(j-6)),0)
 @lru_cache(None)
 def pay(i,T):
  a,b=T;v=[0,0,0]
  for j in range(11):
   t=(a>>j&1)-(b>>j&1)
   if t:
    for s,x in enumerate(unit(i,j)):v[s]+=x*t
  return tuple(v)
 def delta(A,B):return (A&~B,B&~A)
 def best(i,forms):
  old=forms[0]
  for t in forms[1:]:
   c=cmp(pay(i,old),pay(i,t))
   if c==0:assert t==old # genuine physical tie only; max does not split.
   if c>0:old=t
  return old
 def head(i,A):
  if not A:return 0
  possible=[j for j in range(10)if A>>j&1]
  assert possible
  c=possible[0]
  for j in possible[1:]:
   z=cmp(unit(i,c),unit(i,j));assert z!=0
   if z<0:c=j
  return A^(1<<c)
 B=[];names=set()
 for s in (MENU[str(k)]+" "+EXTRA.get(k,"")).split():
  o=int(s[0]);f=list(map(int,s[1:]))
  for bulk in (range(3) if N>9 else [0]):
   w=f+[bulk]*min(2,max(0,N-9))
   name=(o,tuple(w));assert name not in names;names.add(name)
   M=[sum(1<<j for j,h in enumerate(w)if h==q)for q in range(3)]
   E=[]
   for i in range(3):
    K=M[i]
    if i==o:E.append((best(i,[Z]+[delta(head(i,M[j]),K)for j in range(3)if j!=i]),None))
    else:
     ok=True
     for r in [M[o],head(i,M[3-i-o])]:
      p=cmp(pay(i,(r,0)),pay(i,(K,0)))
      if p==0:assert r==K
      if p<0:ok=False;break
     if not ok:break
     E.append((Z,delta(K,head(i,M[o]))if M[o]else None))
   if len(E)==3:B.append(E)
 C=[defaultdict(lambda:[set(),set()])for i in range(3)]
 F=[{}for _ in range(3)]
 for b in B:
  for i,t in enumerate(b):
   for j,T in enumerate(t):
    if T is None:continue
    f=pay(i,T);v=ev(f);assert v>=0
    if v==0:assert T==Z
    if v in F[i]:assert cmp(F[i][v],f)==0
    F[i][v]=f;C[i][v][j].add(T)
 ID=[];D=[]
 for i,d in enumerate(C):
  idx={};p=0;last=None
  for v,(lo,hi)in sorted(d.items()):
   if last is not None:assert cmp(last,F[i][v])>0
   last=F[i][v]
   unsafe=bool(v and lo and hi and len(lo|hi)>1)
   idx[v]=(p+int(unsafe),p);p+=1+int(unsafe)
  ID.append(idx);D.append(p)
 BB=[[(ID[i][ev(pay(i,L))][0],D[i]if H is None else ID[i][ev(pay(i,H))][1])for i,(L,H)in enumerate(b)]for b in B]
 nx,ny,nz=D;floor=10000
 for x in range(nx):
  event=[[]for _ in range(ny+1)]
  for (l,h),(j,k),(a,b) in BB:
   if l<=x<h:event[j].append((a,b,1));event[k].append((a,b,-1))
  diff=[0]*(nz+1)
  for y in range(ny):
   for j,k,h in event[y]:diff[j]+=h;diff[k]-=h
   c=0
   for z in range(nz):c+=diff[z];floor=min(floor,c)
 assert floor>=8
 return len(B),D,floor
if __name__=='__main__':
 for m in [*range(5,24),0]:print(m,proof(m))

```
