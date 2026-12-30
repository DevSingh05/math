"""Check the gamma quotient coefficients through relative order four."""

import sympy as s
from itertools import product
from math import factorial

u, v = s.symbols("u v")
z2, z3, z4 = s.symbols("z2 z3 z4")


def cut(y, x, n):
    return s.expand(y).coeff(x, n)


def quotient(k):
    T = s.symbols("t:" + str(k))

    def B(n):
        return sum(t**n for t in T) - sum(T) ** n

    l2, l3, l4 = z2 * B(2) / 2, -z3 * B(3) / 3, z4 * B(4) / 4
    r = s.Poly(s.expand(l2 + l3 + l4 + l2**2 / 2), *T)
    # All terms from proper subsets have a missing variable.
    return {
        tuple(e - 1 for e in idxs): coef for idxs, coef in r.terms() if min(idxs) >= 1
    }


def c(n):
    res = 0
    for k in range(1, n + 1):
        f = quotient(k)
        for j in product(range(n - k + 1), repeat=k):
            if sum(j) != n - k:
                continue
            for derivatives, weight in f.items():
                if any(d > t for d, t in zip(derivatives, j)):
                    continue
                res += (
                    weight
                    * s.prod(
                        ((-u) ** (t - d) + (-v) ** (t - d))
                        * factorial(t)
                        / factorial(t - d)
                        for d, t in zip(derivatives, j)
                    )
                    / factorial(k)
                )
    return s.expand(res)


for n in range(1, 5):
    d = c(n)
    print(n, d)
    assert s.expand(d - d.subs({u: v, v: u}, simultaneous=True)) == 0
    if n == 1:
        assert d == 0
    if n == 2:
        assert d == -2 * z2
    if n == 3:
        assert s.expand(d - 2 * z2 * (u + v) - s.Rational(20, 3) * z3) == 0
