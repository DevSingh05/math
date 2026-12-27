"""Finite checks for Endpoint II. Python 3.10+, no third-party packages."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, comb
from cmath import exp, pi


def mu(n):
    r, p = 1, 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            r *= -1
        p += 1
    return -r if n > 1 else r


def divs(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def grids():
    # Compare centers and exact radii in units of epsilon. Compare signed
    # multisets, not just one evaluation point of the sums of indicators.
    cases = 0
    for d in range(1, 81):
        for q in range(1, 30):
            got = Counter()
            for k in divs(d):
                t = q // gcd(k, q)
                if d % (k*t):
                    continue
                for v in divs(d // (k*t)):
                    g = d // (k*t*v)
                    for a in range(t*g):
                        if gcd(a, g) == 1:
                            got[(F(a,t*g), F(1,k*k*t*t*v*v*g*g))] += mu(k)
            truth = Counter((F(a,d), F(1,d*d)) for a in range(d)
                            if d % q == 0 and gcd(a,d) == 1)
            assert got == truth, (d, q)
            cases += 1
    print("Restricted-grid Möbius identity, exact cases", cases)
    cases = 0
    for d in range(1, 55):
        for t in range(1, 32):
            got = Counter()
            for l in divs(t):
                if gcd(d,l) != 1:
                    continue
                b = t*d // l
                for w in range(b):
                    if gcd(w,b) == 1:
                        got[(F(w,b), F(t,l*l*b*b))] += 1
            truth = Counter((F(a,t*d), F(1,t*d*d)) for a in range(t*d)
                            if gcd(a,d) == 1)
            assert got == truth
            cases += 1
    print("Undoing the dilation, exact cases", cases)


def translated():
    count = 0
    for m in range(1, 80):
        for q in range(1, 35):
            for a in range(q):
                if gcd(a,q) != 1:
                    continue
                seen = {}
                for w in range(m):
                    if gcd(w,m) != 1:
                        continue
                    z = w % gcd(m,q)
                    d = (F(w,m) - F(a,q)).denominator
                    assert seen.setdefault(z,d) == d
                    count += 1
    print("Translated denominator by residue, exact checks", count)


def flips():
    p = F(1, 100)
    def law(s):
        pairs = {e:p*p + (F(1,1000) if (e[0]+e[1]) % 3 == 0 else 0)
                 for e in combinations(s,2)}
        weights = dict(pairs)
        for i in s:
            weights[(i,)] = p - sum(b for e,b in pairs.items() if i in e)
        weights[()] = 1-len(s)*p+sum(pairs.values())
        assert min(weights.values()) >= 0
        assert sum(weights.values()) == 1
        return weights
    count = 0
    for size in range(9):
        e = tuple(range(size))
        w = law(e)
        for r in range(size+1):
            for s in combinations(e,r):
                marginal = defaultdict(F)
                for b,y in w.items():
                    marginal[tuple(i for i in b if i in s)] += y
                assert marginal == law(s)
                count += 1
    print("Auxiliary flip-law restrictions, exact cases", count)


def roots():
    err = 0
    for q in range(1, 60):
        for d in range(1, 60):
            g=gcd(d,q)
            t=2**0.5/3
            f=lambda x: abs(1-exp(2j*pi*x))**-2
            actual=sum(f(d*(t+j)/q) for j in range(q))/q
            pred=q/g*f(d*t/g)
            err=max(err, abs(actual/pred-1))
    print("Lifts, 3481 floating-point cases, maximum relative error", err)
    assert err < 1e-8


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions execute.")
    grids()
    translated()
    flips()
    roots()
    print("All finite tests passed. These do not certify the asymptotic estimates.")
