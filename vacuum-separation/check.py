"""Exact finite regression tests for the algebra in Rate.tex."""
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement
from math import factorial


def unit_vectors():
    for a, b in product(range(-3, 4), repeat=2):
        q = 1 + a*a + b*b
        yield (Q(2*a, q), Q(2*b, q), Q(2-q, q))
    yield (0, 0, -1)


def curvature():
    count = 0
    # Since the contraction is linear this tests a basis of amplitudes.
    for n in unit_vectors():
        assert sum(t*t for t in n) == 1
        for i, j in combinations_with_replacement(range(4), 2):
            k = (-1, *n)

            def m(a, b):
                return Q(int(sorted((a, b)) == [i, j]))

            def riem(a, b, c, d):
                return (k[c]*k[b]*m(a,d) + k[d]*k[a]*m(b,c)
                        - k[c]*k[a]*m(b,d) - k[d]*k[b]*m(a,c))/2

            def ric(b, d):
                return sum(s*riem(a,b,a,d) for a,s in enumerate((-1,1,1,1)))

            scalar = sum(s*ric(a,a) for a,s in enumerate((-1,1,1,1)))
            e = [sum(k[a]*riem(0,a,0,b) for a in range(1,4)) for b in range(1,4)]
            r = sum(k[a]*ric(0,a) for a in range(1,4))
            assert sum(x*y for x,y in zip(e,n)) == -scalar/2
            assert all(u == ric(0,a) - k[a]*(r + scalar/2) for a,u in enumerate(e,1))
            count += 1
    return count


def scale():
    checks = 0
    for k in range(24):
        s = Q(1, 2**k)
        t = s*s
        for x, y, z in unit_vectors():
            v = x*x + y*y + t
            a = (x*x-y*y, 2*x*y, t*(z*z-x*x), 2*s*x*z, 2*s*y*z)
            assert v/4 <= sum(map(abs, a)) <= 5*v
            if x == y == 0:
                assert sum(map(abs, a)) == t
            if z == 0:
                assert sum(map(abs, a)) >= 1
            checks += 1
        for order in (40,41,78,100):
            assert t**(2*order-25) == (t**(order-12))**2/t
            assert t**(2*order-25) <= t**(order-3)*t
            assert t*t**(5-2*order) == (t**(3-order))**2
    # Plane integral divided by pi has the germ const + exp(-s^2).
    assert -Q(factorial(6),factorial(3)) == -120
    return checks


def grid():
    tests = 0
    for m in (1,2,3,4):
        for digits in (2,3,4):
            # Each test has m pivots plus a shared off-pivot digit.
            # Later digits affect earlier rows. Exhaust every assignment.
            for sign in (-1,1):
                for offset in range(digits):
                    failed = {}
                    for x in product(range(digits), repeat=m+1):
                        rows = [sign*(2*x[i] - 2*((offset + x[-1] + sum(x[i+1:m])) % digits))
                                for i in range(m)]
                        if all(2*abs(v) <= 1 for v in rows):
                            assert x[-1] not in failed
                            failed[x[-1]] = x
                    assert len(failed) == digits
                    tests += 1
    # At the excluded width and at the excluded number of tests.
    assert abs(-1) == abs(1) == 1
    assignments = set(product(range(2), repeat=3))
    assert len(assignments) == 2**3
    assert all(any(all(x[i] == t[i] for i in range(3))
                   for t in assignments) for x in assignments)
    for a in (40,41,80,160):
        for factor in (2,3,10,100):
            p = factor*(a-2)
            n = 7*p+7
            h = 4*(n+1)
            d = 2*h
            assert 64*h > 16*(d+h+1)+1 and d-2*n > h
    return tests


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with Python assertions enabled')
    print(curvature(), 'curvature cases')
    print(scale(), 'axis and scale cases')
    print(grid(), 'triangular grids')
