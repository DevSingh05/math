"""Independent diagnostics of the fourth edition. All computations exact."""

from fractions import Fraction as Q
from collections import Counter
from itertools import permutations, product
from math import gcd


def curves():
    js = []
    for b in (1, 2):
        delta = -16 * (4 + 27 * b * b)
        j = Q(1728 * 4, 4 + 27 * b * b)
        js.append(j)
        assert (delta % 31 == 0) == (b == 1)
        assert j.denominator != 1
        assert (j.denominator % 31 == 0) == (b == 1)
        print("constant", b, "disc", delta, "j", j)

    def trace(p, b):
        return p - sum(
            1
            for x, y in product(range(p), repeat=2)
            if (y * y - x * x * x - x - b) % p == 0
        )

    for p in (3, 5, 11, 13, 17, 19, 23, 29):
        t = [trace(p, b) for b in (1, 2)]
        if t[0] ** 2 != t[1] ** 2:
            print("different squared traces at", p, t)
            break
    else:
        raise AssertionError()


def outer(power, degree):
    weights = list(range(degree, -degree - 1, -2))
    terms = Counter()
    for i, j in product(weights, repeat=2):
        a, b = i, j
        xi = eta = 0
        for _ in range(power):
            xi += a
            eta += b
            a, b = b, a
        if (a, b) == (i, j):
            terms[xi, eta] += 1
    assert terms[degree * power, degree * power] == 1
    assert all(u <= degree * power and v <= degree * power for u, v in terms)
    if power % 2:
        assert len(terms) == degree + 1
    return terms


def compare():
    for j in range(1, 14):
        t = [outer(j, m) for m in range(9)]
        assert len(set(frozenset(x.keys()) for x in t)) == 9
    print(
        "Outer swap on products of two irreducibles: highest monomial through degree 8 and power 13."
    )
    A = [
        g
        for g in permutations(range(5))
        if sum(g[i] > g[k] for i in range(5) for k in range(i + 1, 5)) % 2 == 0
    ]
    assert len(A) == 60

    def character(x, k):
        a = list(range(5))
        for _ in range(k):
            a = [x[i] for i in a]
        return sum(i == v for i, v in enumerate(a)) - 1

    powers = range(1, 12)
    char = {g: [character(g, k) for k in powers] for g in A}
    classes = []
    for flag in (0, 1, 2):
        counts = Counter()
        for g, h in product(A, A):
            indicators = []
            for j in powers:
                s, t = char[g][j - 1], char[h][j - 1]
                first = outer(j, 1)
                second = first if flag == 0 else outer(j, 2)
                if flag == 2:
                    t = 1
                f = {ij: ct * s for ij, ct in first.items() if ct * s}
                g2 = {ij: ct * t for ij, ct in second.items() if ct * t}
                assert (not f) == (s == 0) and (not g2) == (t == 0)
                assert (f == g2) == ((s == t) if flag == 0 else (s == 0 and t == 0))
                indicators.append((not f, not g2, (f == g2)))
            counts[tuple(indicators)] += 1
        assert sum(counts.values()) == 3600
        print("abstract finite-label Boolean test", flag, "patterns", len(counts))
    # Equal-rank construction over A5²×SU2² with same finite rank; first and second recipes.
    for m in (2, 3, 4):
        for j in powers:

            def coeff(a, index):
                return {
                    (h * j * index, h * j * (1 - index)): a
                    for h in range(1 - m, m, 2)
                    if a
                }

            for g, h in product(A, A):
                a, b = char[g][j - 1], char[h][j - 1]
                assert (coeff(a, 0) == coeff(b, 0)) == (a == b)
                assert (coeff(a, 0) == coeff(b, 1)) == (a == 0 and b == 0)
    print("Equal-rank construction at n=8,12,16 verified.")


def rank():
    p = 47
    assert p * p == 2209
    assert not any(p % d == 0 for d in range(2, 7))
    assert 2 * p - 1 == 3 * 31 and 2 * p + 1 == 5 * 19
    assert p - 1 == 2 * 23 and p + 1 == 16 * 3
    assert all(
        q**j + s != p * (q + s)
        for q in range(2, 10)
        for j in range(3, 8)
        for s in (-1, 1)
    )
    A = Q(1, p) + (1 - Q(1, p)) * (1 - Q(1, p * p)) / 3
    h, c = Q(2, p), Q(2, p * (p * p - 1))
    I = c * c + h * h + ((1 - c - h) ** 2 + p * p * c * c) / 2
    B = (
        c * c
        + h * h
        + sum(
            Q(sum(gcd(j, d) == 1 for j in range(1, d + 1)), n) ** 2
            for n in (p - 1, p + 1)
            for d in range(2, n + 1)
            if n % d == 0
        )
    ) / 2
    assert A > B
    assert 1 - A == Q(67758, 103823)
    assert Q(3, 4) - I / 2 < Q(55, 100)
    print("rank 2209: non-twist trace", Q(3, 4) - I / 2, "whole polynomial", 1 - A)


if __name__ == "__main__":
    curves()
    compare()
    rank()
