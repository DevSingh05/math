"""Finite exact checks of the divisor weights, shifted rows and prediction formula."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import gcd

def phi(q):
    return sum(gcd(a,q)==1 for a in range(q))

def grids():
    for changes in product((0,1),repeat=3):
        ds=[a+b for a,b in zip([6,10,15],changes)]
        counts=Counter(F(j,d) for d in ds for j in range(d))
        for t,n in counts.items():
            assert n==sum(d%t.denominator==0 for d in ds)
        u,v,w=ds
        assert len(counts)==sum(ds)-gcd(u,v)-gcd(v,w)-gcd(w,u)+gcd(gcd(u,v),w)
        print('Steps',*ds,'have',len(counts),'distinct grid points')

def mass():
    totient={q:phi(q) for q in range(1,401)}
    for q in totient:
        counts=Counter(q//gcd(a,q) for a in range(q))
        assert sum(counts.values())==q
        assert counts=={r:t for r,t in totient.items() if q%r==0}
    print('Verified the reduced denominator law for steps 1 through 400.')

def a(M,j):
    return max(F(0),1-F(abs(j),M))

def v(M,j):
    return 2*a(2*M,j)-a(M,j)

def check(J,K):
    m,L=J//K,J*2**(K-1)
    coeff=defaultdict(F)
    for d in range(-2*L,2*L+1):
        w=sum(v(J*2**i,d) for i in range(K))/K-v(m,d)
        assert 0<=w<=1 and (not w or m<abs(d)<2*L)
        if not w:
            continue
        for j in range(J+1,3*J):
            coeff[d*j]+=a(J,j-2*J)*w/J
    assert all(c>0 and F(J**2,K)<abs(i)<6*J*L and coeff[-i]==c
               for i,c in coeff.items())
    # An independent expansion using a pair of uniform indices for each kernel.
    other=defaultdict(F)
    for M,scale in [(m,-1)]+[(J*2**i,F(1,K)) for i in range(K)]:
        for b,factor in ((2*M,2),(M,-1)):
            for u in range(J):
                for v0 in range(J):
                    for diff in range(1-b,b):
                        other[(2*J+u-v0)*diff]+=F(scale*factor*(b-abs(diff)),b*J**2)
    assert coeff=={n:c for n,c in other.items() if c}
    assert sum(coeff.values())==3*(F(J*(2**K-1),K)-m)
    return len(coeff)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    grids()
    mass()
    cases=[(2*k+j,k) for k in (2,3,4) for j in (0,1,3)]
    print('Verified',len(cases),'product stencils with',
          sum(check(*args) for args in cases),'nonzero coefficients.')
