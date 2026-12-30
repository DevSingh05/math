"""Arithmetic checks for prime-degree discrepancy spectra."""
from fractions import Fraction as Q
from math import factorial, isqrt
from collections import Counter


def isprime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p)+1))


def prime_power(n):
    for p in range(2, isqrt(n)+1):
        if n % p == 0:
            while n % p == 0:
                n //= p
            return n == 1
    return True


def good(p):
    if p <= 23 or not isprime(p):
        return False
    if any(prime_power(2*p+d) or not ((p+d)&(p+d-1)) for d in (-1,1)):
        return False
    for q in range(2, isqrt(2*p)+1):
        a=3
        while q**(a-1) <= 2*p:
            if any(q**a+d == p*(q+d) for d in (-1,1)):
                return False
            a+=1
    return True


def spectrum(p):
    D = lambda n: sum(Q((-1)**j, factorial(j)) for j in range(n+1))
    b = 1-D(p)
    eps = Q(p-1, factorial(p))
    s = b-eps
    assert Q(5,8)<s<b<b+eps<Q(2,3)
    for j in range(3):
        for d in (-1,1):
            n = p+1-j
            assert (D(n)+d*Q(n-1, factorial(n)))/factorial(j)<Q(1,2)
    vals = {Q(r-1,r)*a for r in (2,3,4) for a in (s,b)}
    vals.update(b-s/(2*r) for r in (1,2))
    vals.update((1-Q(j,p))/2 for j in (1,2))
    mset = {m for m in range(3,p+2) if (p+1)%m==0}
    mset |= {4*d for d in range(2,p) if (p-1)%(2*d)==0 or (p+1)%(2*d)==0}
    mset.add(24)
    if p%8 in (1,7):
        mset.add(48)
    if p%5 in (1,4):
        mset.add(120)
    E = lambda m: 1-Q(p**2-1,m*p*p)
    vals.update(E(m)/2 for m in mset)
    if 3 in mset:
        vals.add(E(3)*Q(2,3))
    vals.add((1-Q(1,p)+Q(1,p*p)-Q(1,p**3))/2)
    assert max(vals)<Q(1,2)
    short = sorted(x for x in vals if x<Q(2,5))
    expected = [s/2,b/2,(b+eps)/2]
    if p%3==2:
        expected.append(E(3)/2)
    if p%4==3:
        expected.append(E(4)/2)
    assert short==expected
    return mset, vals,short


def subgroup(p,d):
    # Validate realizations of the exceptional orders via the triangle presentation.
    def mul(a,b):
        x,y,z,w=a
        h,j,k,l=b
        return tuple(i%p for i in (x*h+y*k,x*j+y*l,z*h+w*k,z*j+w*l))
    A = (0,p-1,1,0)
    I = (1,0,0,1)
    h = (p+1)//2
    t = next(t for t in range(1,p) if (1-t, t*t-2, t*t-t-1)[d-3]%p==0)
    x,y = next((x,y) for x in range(p) for y in range(p) if (x*x+y*y-t*t+3)%p==0)
    B = tuple(i*h%p for i in (1+x,y+t,y-t,1-x))
    U = {I}
    queue = [I]
    while queue:
        g=queue.pop()
        for a in (A,B):
            e=mul(a,g)
            if e not in U:
                U.add(e)
                queue.append(e)
    assert len(U)==(24,48,120)[d-3]
    return len(U)


if __name__=='__main__':
    cnt=Counter()
    for p in range(24,1000):
        if good(p):
            M,V,W=spectrum(p)
            if p<100:
                print(p,sorted(M),len(V),'values under 1/2,',len(W),'under 2/5')
            cnt[p%12]+=1
            subgroup(p,3)
            if p%8 in (1,7):subgroup(p,4)
            if p%5 in (1,4):subgroup(p,5)
    print('Good primes through 1000 by residue modulo 12:', sorted(cnt.items()))
