"""Exact finite checks for triangular cosets and the random-sampling threshold."""
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter
from pathlib import Path
import sys

root=Path(__file__).resolve().parent
sys.path.insert(0,str(root))
from sampling import I,normal_tail,require,log2

def intervals():
    R=I(*normal_tail())
    def h(x): return -x*log2(x)-(1-x)*log2(1-x)
    def sign(x): return h(x)+(1-x)*log2(I(3))-2*(1-R)
    p=I('.245949691605828','.245949691605830')
    require(sign(I(p.l)).u<0<sign(I(p.u)).l and p.u<F(1,4),'smaller root')
    u=(1-p)/3
    mu=u+p
    beta=h(mu)-1+R
    transition=R+beta
    s=log2(4*u)-R
    def check(name,x,lo,hi):
        require(F(lo)<x.l<=x.u<F(hi),name)
        print(name,float(x.l),float(x.u))
    require(0<R.l<R.u<transition.l<transition.u<(u-p).l<(u-p).u<s.l,'regimes')
    check('first-row transition',transition,'.0000423046841','.0000423046842')
    check('threshold at z-R',(s-R)/(1-R),'.0077070857938','.0077070857940')
    check('threshold at 1-R',(1-2*R)/(1-R),'.9999683277550','.9999683277551')

def rm(m,d):
    words=[0]
    for j in range(1<<m):
        if j.bit_count()<=d:
            v=sum(1<<i for i in range(1<<m) if i&j==j)
            words.extend([w^v for w in words])
    return words

def expand(x,positions):
    return sum(((x>>j)&1)<<i for j,i in enumerate(positions))

def triangle():
    tests=0
    for m in (2,3):
        for d in range(m+1):
            words=rm(m,d)
            for b in range(1,m):
                patterns=sorted(range(1<<b),key=lambda i:i.bit_count())
                for selector in combinations(range(m),b):
                    other=[j for j in range(m) if j not in selector]
                    fibers={}
                    for w in words:
                        prefix=()
                        for i in patterns:
                            sl=expand(i,selector)
                            t=sum(((w>>(sl|expand(j,other)))&1)<<j for j in range(1<<(m-b)))
                            fibers.setdefault(prefix,set()).add(t)
                            prefix+=(t,)
                    for prefix,slice_values in fibers.items():
                        i=patterns[len(prefix)]
                        v=min(slice_values)
                        require({w^v for w in slice_values}==set(rm(m-b,d-i.bit_count())),'fiber is translated local code')
                        tests+=1
    print('exact triangular cosets',tests)

def products():
    # Test the distributional identity underlying the conditional entropy
    # calculation. Matching unnormalized integer masses suffice.
    tests=0
    for rows in (1,2):
        alphabet=range(1<<rows)
        for m in (1,2):
            n=1<<m
            for d in range(-1,m+1):
                codes=rm(m,d)
                group=list(product(codes,repeat=rows))
                def plus(a,b):return tuple(i^j for i,j in zip(a,b))
                def pack(x):return tuple(sum(((x[j]>>i)&1)<<j for j in range(n)) for i in range(rows))
                def coset(a):return min(plus(a,b) for b in group)
                reps={pack(x):coset(pack(x)) for x in product(alphabet,repeat=n)}
                for side in product(range(2),repeat=n):
                    source=Counter()
                    mixed=Counter()
                    for x in product(alphabet,repeat=n):
                        # Joint source mass given an arbitrary side pattern.
                        w=1
                        for a,b in zip(x,side):
                            w*=(3*a+2*b+1)%7
                        z=pack(x)
                        source[reps[z]]+=w
                        for c in group:mixed[plus(z,c)]+=w
                    for z,h in reps.items():
                        require(mixed[z]==source[h],'uniform conditional coset')
                        tests+=1
    print('exact syndrome identities',tests)

if __name__=='__main__':
    intervals()
    triangle()
    products()
