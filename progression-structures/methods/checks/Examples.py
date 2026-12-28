"""Exact finite examples for the prediction note, using only the standard library."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import comb, isqrt, prod
from collections import Counter


def four():
    independent = list(product((-1, 1), repeat=4))
    parity = [x for x in independent if prod(x) == -1]
    for k in (1, 2, 3):
        for s in combinations(range(4), k):
            def law(words):
                counts = Counter(tuple(w[i] for i in s) for w in words)
                return {x: Q(n,len(words)) for x,n in counts.items()}
            assert law(independent) == law(parity)
    assert {abs(sum(x)) for x in parity} == {2}
    loss = sum((x[3] - (-x[0] if x[0]==x[1]==x[2] else 0))**2 for x in parity)
    assert Q(loss,len(parity)) == Q(3,4)
    print("Four signs: all marginals through size three agree. Threshold mean squared loss = 3/4.")


def walk(x, bound):
    # For these examples all linear forecasts are zero, so the innovations
    # are the signs, and a=1 can be used in place of the slack choice 1/4.
    def val(n,s):
        return Q(sum(comb(n,j)*max(0,abs(s+2*j-n)-bound)
                     for j in range(n+1)), 2**n)
    s = 0
    result = val(len(x),0)
    for n,t in zip(reversed(range(len(x))),x):
        up,down=val(n,s+1),val(n,s-1)
        slope=(up-down)/2
        assert abs(slope)<=1
        result += slope*t
        s += t
        assert result == val(n,s)
    assert result == max(0,abs(s)-bound)
    return val(len(x),0)


def complementary():
    p=q=(1,)
    cases=0
    for k in range(1,7):
        p,q=p+q,p+tuple(-z for z in q)
        m=2**k
        assert len(p)==len(q)==m
        for h in range(1,m):
            assert sum(w[j]*w[(j+h)%m] for j in range(m) for w in (p,q))==0
        B=max(abs(sum(p)),abs(sum(q)))
        for w in (p,q):
            for j in range(m):
                stake=walk(w[j:]+w[:j],B)
                assert stake>0 or m==2
                cases+=1
    print("Complementary pairs: zero cyclic pair correlation at every nonzero lag through period 64.")
    print("Secant identities checked on",cases,"shifted rows.")


if __name__=="__main__":
    assert __debug__
    four()
    complementary()
