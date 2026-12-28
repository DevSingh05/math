"""Independent exact enumeration for the two remaining quadratic growth rates.

The code chooses the three diagonal entries first, then all compatible
nonnegative rows. A loop and strong connectivity imply primitivity. For
three vertices, testing every row and column for a nonzero off-diagonal
entry tests the outgoing edge condition on all nontrivial subsets.

Hensel lifting computes the even root delta of X^2-X+D/4 modulo 2^270.
The vector M^2 1 - 2 delta M 1 lies on the odd-root eigenline when delta
is exact. Normalization divides out fewer than 20 factors of two, leaving
at least 250 correct bits. The largest needed binomial degree is seven,
losing at most four bits. The quotient coefficient of order j needs only
29(j+1) bits, at most 203. Each scaled coefficient is an integer obtained
by multiplying the quotient coefficient by D[0]^(j+1), where D in the
taylor function denotes the denominator series.

A matrix is counted once up to simultaneous permutations. The reported
degree is the first failing coefficient across all coordinates. Reversing
the two loops can find a different witness for the same ordering.
"""
from itertools import product, permutations
from math import gcd,comb,prod
from collections import Counter
def matrices(bound,targets):
    rows=[r for r in product(range(bound+1),repeat=3) if 1<=sum(r)<=bound]
    buckets={i:[[],[],[]] for i in range(bound+1)}
    for r in rows:
        for j in range(3):
            if sum(r)!=r[j]: buckets[r[j]][j].append(r)
    for T,D in targets:
        for a,e in product(range(bound), repeat=2):
            i=T-a-e
            if not 0<=i<bound:continue
            for u in buckets[a][0]:
                _,b,c=u
                for v in buckets[e][1]:
                    d,_,f=v
                    h=a*e+a*i+e*i-D-b*d
                    for w in buckets[i][2]:
                        g,j,_=w
                        if c*g+f*j!=h: continue
                        if a*(e*i-f*j)+b*(f*g-d*i)+c*(d*j-e*g): continue
                        if not (b or j) or not (d or g) or not (f or c): continue
                        M=(u,v,w)
                        if any(tuple(tuple(M[x][y] for y in p) for x in p)<M for p in permutations(range(3))):continue
                        yield (T,D),M
from functools import lru_cache
import sys
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def times(M,x):
    return tuple(dot(row,x) for row in M)

def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])

def primitive(a):
    g=gcd(*a)
    if next(t for t in a if t)<0:
        g=-g
    return tuple(t//g for t in a)

def basis(rows):
    return next((x,y) for x,y in permutations(rows,2) if any(cross(x,y)))

@lru_cache(None)
def orderings(r):
    if not sum(r):
        return [()]
    return [(i,)+w for i in range(3) if r[i]
             for w in orderings(tuple(c-(j==i) for j,c in enumerate(r)))]

@lru_cache(None)
def extreme(w,k):
    r=[0]*3
    parity=0
    for j in w:
        r[j]+=(-1)**parity
        parity=(parity+k[j])%2
    return tuple(r)

def image(W,k):
    cols=list(zip(*(extreme(w,k) for w in W)))
    for a,b in permutations(cols,2):
        n=cross(a,b)
        if any(n):
            assert not any(dot(n,c) for c in cols)
            return dot(n,k)==0
    return any(any(c) and not any(cross(c,k)) for c in cols)

@lru_cache(None)
def choose(a,k):
    return comb(a,k) if a>=0 else (-1)**k*comb(k-a-1,k)

def taylor(M,W,k,z,D0,d=6):
    # P is a list of coefficient matrices, with P[0] initially the identity.
    P=[[[int(r==i and t==0) for i in range(3)] for r in range(3)] for t in range(d+1)]
    idx=next(i for i,c in enumerate(cross(z,k)) if c%4==2)
    for _ in range(d+1):
        B=[[[0]*3 for i in range(3)] for t in range(d+1)]
        for i,w in enumerate(W):
            off=0
            for j in w:
                for t in range(d+1):
                    B[t][i][j]+=choose(off,t)
                off+=z[j]
        P=[[[sum(B[s][i][l]*P[t-s][l][j] for s in range(t+1) for l in range(3))
              for j in range(3)] for i in range(3)] for t in range(d+1)]
        z=times(M,z)
    Q=[tuple(choose(x,t+1) for x in z) for t in range(d+1)]
    R=[[sum(dot(Q[s],cross(k,col)) for s in range(t+1)
           for col in [tuple(row[i] for row in P[t-s])]) for t in range(d+1)] for i in range(3)]
    D=R[idx]
    den=2*abs(D0)**(d+1)
    assert abs(D[0])&-abs(D[0])==den
    scaled=[[] for _ in R]
    for n in range(d+1):
        for coeff,L in zip(R,scaled):
            val=coeff[n]*D[0]**n-sum(D[j]*D[0]**(j-1)*L[n-j] for j in range(1,n+1))
            if val % (den**(n+1)):
                return n
            L.append(val)
    return None

def ord2(g):
    assert g
    return (abs(g)&-abs(g)).bit_length()-1

def root(M,T,D,bits=270):
    # The even root of X^2-(T/2)X+D/4 by binary Hensel lifting.
    delta=0
    for j in range(1,bits):
        if (delta*delta-(T//2)*delta+D//4) % (2**(j+1)):
            delta+=2**j
    assert not (delta*delta-(T//2)*delta+D//4) % 2**bits
    x=times(M,(1,1,1))
    p=tuple(a-2*delta*b for a,b in zip(times(M,x),x))
    r=ord2(gcd(*p))
    assert r<20
    z=tuple(a//(2**r) for a in p)
    assert not any((a-(T-2*delta)*b)%2**(bits-r) for a,b in zip(times(M,z),z))
    return z

def scan(bound,T,D):
    counts=Counter()
    for _,M in matrices(bound,[(T,D)]):
        k=primitive(cross(*basis(M)))
        z=root(M,T,D)
        cnt=prod(len(orderings(r)) for r in M)
        counts['matrices']+=1
        counts['orderings']+=cnt
        if any((x-y)%2 for x,y in zip(k,z)):
            continue
        counts['parity']+=cnt
        for W in product(*(orderings(row) for row in M)):
            if not image(W,k):
                continue
            counts['image']+=1
            assert ord2(gcd(*cross(z,k)))==1
            d=taylor(M,W,k,z,D)
            if d:
                counts['degree'+str(d)]+=1
            else:
                counts['unresolved']+=1
                if counts['unresolved']<=4: print('Survivor',M,W,k)
    print('limit',bound,'trace',T,'product',D,dict(sorted(counts.items())),flush=True)
    return counts

if __name__=='__main__':
    assert __debug__
    bound=int(sys.argv[1]) if len(sys.argv)>1 else 7
    for D in (-16,-32):
        counts=scan(bound,2,D)
        assert not counts['unresolved']
