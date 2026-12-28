"""Independent integer test at growth 2+2 sqrt(2).
Pass a bound on the replacement size as a command-line argument.
Exhaust all triples of admissible count rows up to the stated bound,
with simultaneous relabelling of letter names. The determinant is computed in a basis of image columns.
The Taylor test multiplies truncated prefix matrices forwards, then tests division
by a series with pivot of minimal valuation. For numerator R_i, denominator
D, store h_n = D(0)^(n+1) times the nth quotient coefficient. Divisibility
of h_n by the 2-part of that power is precisely integrality at two.
The identity R(0) = (-4)^(d+1) (z x k) follows by projecting the free
test column along k to the plane and using det(M|plane) = -4.
"""
from collections import Counter
from functools import lru_cache
from itertools import product, permutations
from math import gcd, comb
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

def matrices(bound):
    rows=[r for r in product(range(bound+1),repeat=3) if 1<=sum(r)<=bound]
    for M in product(rows,repeat=3):
        if sum(M[i][i] for i in range(3))!=4:
            continue
        if dot(M[0],cross(M[1],M[2])) or sum(M[i][j]*M[j][i] for i,j in product(range(3),repeat=2))!=24:
            continue
        # In a strongly connected graph each nonempty proper subset has
        # an outgoing edge. Trace four supplies a loop.
        if min(map(sum,zip(*M)))==0 or any(sum(M[i])==M[i][i] or sum(r[i] for r in M)==M[i][i] for i in range(3)):
            continue
        yield M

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
def prefixes(w,a,b):
    x=y=0
    e=[[] for _ in range(3)]
    for j in w:
        e[j].append((x,y))
        x+=a[j]
        y+=b[j]
    return e

def lines(W,a,b):
    e=[prefixes(w,a,b) for w in W]
    F=Counter()
    for i,j,l in permutations(range(3)):
        sign=1 if (j-i)%3==1 else -1
        for p,q,r in product(e[0][i],e[1][j],e[2][l]):
            F[p[0]+q[0]+r[0],p[1]+q[1]+r[1]]+=sign
    E=[p for p in F if F[p]]
    if not E:
        return
    x,y=E[0]
    slopes={primitive((v-y,x-u)) for u,v in E[1:]}
    for i,j in slopes:
        G=Counter()
        for u,v in E:
            G[i*u+j*v]+=F[u,v]
        if not any(G.values()):
            yield primitive(tuple(i*s+j*t for s,t in zip(a,b)))

@lru_cache(None)
def choose(a,k):
    return comb(a,k) if a>=0 else (-1)**k*comb(k-a-1,k)

def taylor(M,W,k,z,d=5):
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
    assert abs(D[0])&-abs(D[0])==2*4**(d+1)
    scaled=[[] for _ in R]
    for n in range(d+1):
        for coeff,L in zip(R,scaled):
            val=coeff[n]*D[0]**n-sum(D[j]*D[0]**(j-1)*L[n-j] for j in range(1,n+1))
            if val % ((2*4**(d+1))**(n+1)):
                return n
            L.append(val)
    return None

def main(bound):
    count=Counter()
    fails=Counter()
    for M in matrices(bound):
        count['matrices']+=1
        sets=[orderings(r) for r in M]
        count['orderings']+=len(sets[0])*len(sets[1])*len(sets[2])
        if any(tuple(tuple(M[i][j] for j in p) for i in p)<M for p in permutations(range(3))):
            continue
        a,b=basis(list(zip(*M)))
        k=primitive(cross(*basis(M)))
        for W in product(*sets):
            if not image(W,k):
                continue
            for z in lines(W,a,b):
                mz=times(M,z)
                if any((t-r)%2 or (s-2*r)%4 for r,t,s in zip(k,z,mz)):
                    continue
                count['triples']+=1
                for _ in range(4):
                    if gcd(*cross(z,k))==2:
                        d=taylor(M,W,k,z,3 if bound<=5 else 5)
                        if d:
                            fails[d]+=1
                            break
                    mz=times(M,z)
                    assert all(t%2==0 for t in mz)
                    z=tuple(t//2 for t in mz)
                else:
                    raise AssertionError((M,W,z))
    print('Max image size',bound)
    print(dict(sorted(count.items())))
    print('First obstruction by degree',dict(sorted(fails.items())))
    assert count['triples']==sum(fails.values())

if __name__=='__main__':
    assert __debug__
    main(int(sys.argv[1]) if len(sys.argv)>1 else 5)
