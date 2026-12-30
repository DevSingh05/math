"""Reproducible arithmetic checks for the prime-degree formula."""
from fractions import Fraction as Q
from math import isqrt, factorial
from sympy import primerange, factorint

def exceptions(N):
    ex = set(primerange(2,24))
    for a in range(3,(2*N).bit_length()+1):
        for q in range(2, isqrt(2*N)+1):
            if q**(a-1)>2*N: break
            ex.add((q**a-1)//(q-1))
            if a%2: ex.add((q**a+1)//(q+1))
    return ex

def good(p,ex):
    return (p not in ex and all(len(factorint(2*p+s))>1 and (p+s)&(p+s-1) for s in (1,-1)))

N=10000
ex=exceptions(N)
goodlist=[int(p) for p in primerange(N+1) if good(int(p),ex)]
print("Number of good primes up to",N,len(goodlist))
print("First good primes",goodlist[:17])
for p in goodlist[:8]:
    u=sum(Q((-1)**i,factorial(i)) for i in range(p+1))
    s=1-u-Q(p-1,factorial(p))
    assert s<=Q(2,3) and s>=Q(3,5)
    assert 1-Q(2,p)>s and 1-Q(p,p*p-1)>s
    assert Q(1,2)-Q(p,p*p-1)>s/2
    print(p, (s/2).numerator*10**12//(s/2).denominator, "trillionths")
for p in [5,7,11,13,29,31,43]:
    # For a chosen upper-left entry a, the trace condition fixes d.
    # The determinant condition gives bc=ad-1, with 2p-1 or p-1 solutions.
    count=sum(2*p-1 if (a*(2-a)-1)%p==0 else p-1 for a in range(p))
    assert count==p*p
    assert Q(count,p*(p*p-1))<=Q(1,3)
print("Trace-two counts and support gaps passed.")
