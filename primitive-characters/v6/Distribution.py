"""Exact finite checks for the neighboring-prime comparison. Python 3.10+."""

from collections import Counter
from fractions import Fraction as Q
from math import gcd


def f_local(l, a):
    return Q(l - 1, l + 1) + Q(2, (l + 1) * l ** (2 * a))


def group(n):
    return min([8] + [i for i in range(3, 8) if (n + 1) % i == 0])


def capped_value(n):
    val = Q(1)
    for prime, cap in [(2, 3), (3, 2), (5, 2), (7, 2)]:
        a = sum((n % prime**i == 0) for i in range(1, cap + 1))
        val *= f_local(prime, a)
    return val


def local_table():
    mass = {3: Q(1, 2), 4: Q(1, 4), 5: Q(1, 16), 7: Q(1, 32), 8: Q(5, 32)}
    bounds = {
        3: Q(17, 48),
        4: Q(47, 144),
        5: Q(329, 1200),
        7: Q(689, 2352),
        8: Q(17, 48),
    }
    mod = 8 * 9 * 25 * 49
    units = [r for r in range(mod) if gcd(r, mod) == 1]
    assert len(units) == 20160
    counts = Counter(map(group, units))
    print(
        "m, probability, conditional B maximum, surplus over 1/m, attaining residue mod",
        mod,
    )
    for m in mass:
        assert mass[m] == Q(counts[m], len(units))
        values = [
            ((capped_value(a - 1) + capped_value(a + 1)) / 2, a)
            for a in units
            if group(a) == m
        ]
        b, a = max(values)
        assert b == bounds[m] and b > Q(1, m)
        assert all(
            (a + i) % l**k != 0
            for i in (-1, 1)
            for l, k in [(2, 3), (3, 2), (5, 2), (7, 2)]
        )
        print(m, mass[m], b, b - Q(1, m), a)


def check_products(limit=25000):
    pf = [[] for _ in range(limit + 1)]
    phi = list(range(limit + 1))
    for l in range(2, limit + 1):
        if not pf[l]:
            for n in range(l, limit + 1, l):
                pf[n].append(l)
                phi[n] -= phi[n] // l
    direct = [0] * (limit + 1)
    for d in range(1, limit + 1):
        for n in range(d, limit + 1, d):
            direct[n] += phi[d] ** 2
    for n in range(1, limit + 1):
        j = n
        val = Q(1)
        for l in pf[n]:
            a = 0
            while j % l == 0:
                a += 1
                j //= l
            val *= f_local(l, a)
        assert val == Q(direct[n], n * n)
    print("Exact divisor products checked up to", limit)
    counts = Counter()
    for p in range(11, limit):
        if phi[p] != p - 1:
            continue
        m = group(p)
        fbar = sum(Q(direct[q], q**2) for q in [p - 1, p + 1]) / 2
        A = Q(1, p) + Q((p - 1) * (p * p - 1), m * p**3)
        B = (
            Q(2, p * (p * p - 1)) ** 2
            + Q(4, p * p)
            + sum(Q(direct[q] - 1, q * q) for q in [p - 1, p + 1])
        ) / 2
        assert Q(1, m) < A < Q(1, m) + Q(1, p)
        assert 0 < B - fbar < Q(1, p * p)
        assert B - fbar == Q(p * p - 4, p * p * (p * p - 1))
        assert fbar <= Q(17, 48)
        counts[m, "A" if A > B else "B"] += 1
    print(
        "All prime inputs to the rational formulas, including excluded primes",
        sorted(counts.items()),
    )


if __name__ == "__main__":
    local_table()
    check_products()
