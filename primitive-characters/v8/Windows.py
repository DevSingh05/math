"""Local arithmetic checks for the five moving windows."""

from math import gcd, prod
from collections import Counter
from fractions import Fraction as Q


def f(q, v):
    return Q(q - 1, q + 1) + Q(2, (q + 1) * q ** (2 * v))


def val(n, l, k):
    return sum(n % (l**j) == 0 for j in range(1, k + 1))


def group(n):
    return next((i for i in (3, 4, 5, 7) if (n + 1) % i == 0), 8)


def pair(n):
    return tuple(prod(f(l, val(n + eps, l, k)) for l, k in caps) / 2 for eps in (-1, 1))


caps = ((2, 3), (3, 2), (5, 2), (7, 2))
M = prod(l**k for l, k in caps)
units = [n for n in range(M) if gcd(n, M) == 1]
print("Units", len(units), "mod", M)
ratios = {3: 1, 4: 1, 5: Q(2, 5), 7: Q(3, 14), 8: 1}
A = Q(5, 48)
pairs = {
    3: (Q(1, 4), A),
    4: (Q(5, 36), Q(3, 16)),
    5: (A, f(5, 1) / 4),
    7: (A, f(7, 1) / 4),
    8: (A, Q(1, 4)),
}
for m in ratios:
    vals = Counter(pair(n) for n in units if group(n) == m)
    B = max(map(sum, vals))
    winners = {p for p in vals if sum(p) == B}
    gap = B - max(sum(p) for p in vals if sum(p) < B)
    assert winners == {pairs[m]}
    a, b = pairs[m]
    assert 4 * a * b == A * (f(m, 1) if m in (5, 7) else 1)
    count = vals[pairs[m]]
    prob = Q(count, len(units))
    rel = prob * 12 / (Q(1, 2) * Q(2, 3))
    assert rel == ratios[m]
    nlist = [n for n in units if group(n) == m and pair(n) == pairs[m]]
    assert all(
        all(x % l**k != 0 for x in (n - 1, n + 1) for l, k in caps) for n in nlist
    )
    print(
        "m",
        m,
        "a",
        a,
        "b",
        b,
        "max",
        B,
        "gap",
        gap,
        "count",
        count,
        "local mass",
        prob,
        "ratio",
        rel,
        "4ab",
        4 * a * b,
        "classes mod 72",
        sorted(set(n % 72 for n in nlist)),
    )
