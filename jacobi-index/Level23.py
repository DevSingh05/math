"""Finite checks for Theorem 6 at level 23. Standard library only.
These compare two independent splitting tests and check the projected
lattice at residue degree 11. They do not compute S-units or prove the
class-field interpretation. Run with assertions enabled.
"""
from collections import Counter
from math import gcd, isqrt

def represented(p):
    # 4p = (2x + y)^2 + 23 y^2. We can negate both variables.
    for y in range(isqrt(4*p//23)+1):
        n=4*p-23*y*y
        z=isqrt(n)
        if z*z==n and (z-y)%2==0:
            x=(z-y)//2
            assert x*x+x*y+6*y*y==p
            return True
    return False

def split_cubic(p):
    # Compute X^p mod (X^3-X-1,p). The unramified cubic splits iff this equals X.
    def mul(u,v):
        w=[0]*5
        for i,a in enumerate(u):
            for j,b in enumerate(v):
                w[i+j]+=a*b
        for i in [4,3]:
            w[i-2]+=w[i]
            w[i-3]+=w[i]
        return tuple(a%p for a in w[:3])
    x=(0,1,0)
    y,t,n=(1,0,0),x,p
    while n:
        if n%2: y=mul(y,t)
        t=mul(t,t)
        n//=2
    return y==x

def check_projection():
    orbit={pow(2,j,23) for j in range(11)}
    assert len(orbit)==11 and 22 not in orbit
    def col(a,b):
        return sum((a*i%23)+(b*i%23)<23 for i in orbit)
    diffs=[col(a,b)-col(1,1) for a in range(1,23) for b in range(1,23) if (a+b)%23]
    assert len(diffs)==462 and gcd(*diffs)==3
    print('Degree 11 projection, binary labels =',len(diffs),'gcd =',gcd(*diffs))

if __name__=='__main__':
    if not __debug__: raise SystemExit('Enable assertions')
    check_projection()
    counts=Counter()
    for p in range(2,100001):
        if p==23 or any(p%d==0 for d in range(2,isqrt(p)+1)): continue
        yes=represented(p)
        assert yes==split_cubic(p)
        f=next(j for j in (1,2,11,22) if pow(p,j,23)==1)
        assert not yes or f in (1,11)
        counts[f,yes]+=1
    print('Form and cubic agree at',sum(counts.values()),'primes through 100000, excluding 23')
    for (f,yes),n in sorted(counts.items()):
        print('residue degree',f,'represented',yes,'count',n)
    assert not represented(47) and all(represented(p) for p in [59,599,691,829,1151])
