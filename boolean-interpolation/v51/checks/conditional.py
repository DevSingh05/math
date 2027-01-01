"""Checks of complementary tests and the conditional prefix comparison."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb
from random import Random

if not __debug__:
    raise RuntimeError("Use assertions.")


@lru_cache(None)
def rank(p, n, k):
    if k < 0:
        return 0
    if k >= n:
        return sum(1 + (a == 4) for a in p if a)
    pivots = {}
    m = 1 << n
    for x, a in enumerate(p):
        if not a:
            continue
        v = sum(1 << z for z in range(m) if z & x == z and z.bit_count() <= k)
        for b in ((1, 2) if a == 4 else (a,)):
            u = v*(b%2 + ((b//2) << m))
            while u:
                j = u.bit_length()
                if j in pivots:
                    u ^= pivots[j]
                else:
                    pivots[j] = u
                    break
    return len(pivots)


def mixed(p, n, k, selectors, center, distance):
    prefix = tuple(4 if a >= 4 or
                   (a and ((center^x) & selectors).bit_count() <= distance and a < 0)
                   else abs(a) for x, a in enumerate(p))
    return rank(prefix, n, k)


def shuffled(p, n, k, b):
    # Numerator over binom(n,b), including constant cutoffs for empty and full.
    if k < 0 or k >= b:
        return rank(p, n, -1 if k < 0 else n)*comb(n, b)
    return sum(comb(j, k)*comb(n-j-1, b-k-1)*rank(p, n, j)
               for j in range(k, k+n-b+1))


def one(p, n):
    # At a positive site test the indicated line, at a negative site
    # add the second form within the prefix. Zero imposes both forms.
    pm = tuple(abs(a) for a in p)
    pb = tuple(max(a, 0) for a in p)
    qc = tuple(abs(a) or 4 for a in p)
    qa = tuple(a if a > 0 else 4 for a in p)
    # For the distance test mark the original zeros as full from the start.
    signed = tuple(a or 4 for a in p)
    w = sum(a < 0 for a in p)
    count = 0
    for k in range(-1, n+1):
        c = rank(qc, n, k)
        f = rank(qa, n, k)-c
        assert f == w-rank(pm,n,n-1-k)+rank(pb,n,n-1-k)
        for b in range(1,n):
            m = n-b
            for cut in range(-1,m+1):
                total = 0
                for pos in combinations(range(n), m):
                    mask = sum(1 << i for i in pos)
                    for center in range(1<<n):
                        if center & mask == center:
                            total += mixed(signed,n,k,mask,center,cut)-c
                # Conditional lower bound after subtracting the shuffle loss.
                den = comb(n,b)*(1<<m)
                h = loss = 0
                for j in range(m+1):
                    c0 = shuffled(qc,n,k-j,b)
                    loss += comb(m,j)*c0
                    if j <= cut:
                        h += comb(m,j)*(shuffled(qa,n,k-j,b)-c0)
                loss = den*c-loss
                assert loss >= 0 and total >= h-loss
                count += 1
    return count


def numeric():
    def atan(a):
        v = sum(Q((-1)**i, (2*i+1)*a**(2*i+1)) for i in range(70))
        return v, v+Q(1,141*a**141)

    al, ah = atan(5)
    bl, bh = atan(239)
    plo, phi = 16*al-4*bh,16*ah-4*bl
    lo = Q(".39894228040143267793994605993438186847585")
    hi = lo+Q("1e-41")
    assert 2*phi*lo**2<1<2*plo*hi**2
    assert Q(".566")**2*plo*(1-Q(".08")**2/2)>1

    def upper(z):
        z = Q(z)
        a = s = z
        for j in range(1,196):
            a *= -z*z/(2*j)
            s += a/(2*j+1)
        # Odd partial sum for the integral of exp(-x^2/2).
        assert s>0
        return Q(1,2)-lo*s
    assert upper("3.1") < Q(".001") and upper("2.9") < Q(".002")
    for a, b in [("3.1","5.48"),("2.9","7.24")]:
        assert (Q("3.72")-Q(a))**2 > 2*(Q(".08")*Q(b))**2
    assert upper("5.48")*Q(".002")+upper("7.24") < Q("6e-11")
    print("Normal constants verified by rational bounds")


if __name__ == "__main__":
    numeric()
    rng = Random(38172)
    for n, number in [(2, None), (3, 150), (4, 50)]:
        opts = list(range(-3,4))
        patterns = product(opts, repeat=4) if n == 2 else (
            tuple(rng.choice(opts) for j in range(1 << n)) for i in range(number))
        print(n, "variables,", sum(one(p,n) for p in patterns),
              "prefix checks with complementary tests")
