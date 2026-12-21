"""Arithmetic and finite examples for Dilations.md. No external packages."""

from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import factorial, gcd


def arithmetic():
    # exp(8/7) > 3, which gives the elementary logarithm inequality.
    assert sum(Q(8, 7) ** i / factorial(i) for i in range(4)) > 3
    assert (2 - Q(8, 7)) / 36 == Q(1, 42)
    assert Q(3) / (1 + Q(1, 7)) == Q(21, 8) < Q(41, 25) ** 2
    assert 17 > (8 * Q(41, 25) - 9) ** 2
    # exp(3 chi) < 2.1... < exp(2 asinh(1/2)).
    assert 17 < Q(21, 5) ** 2 and (1 + Q(21, 5)) ** 3 / 64 < Q(5, 2)
    assert Q(5, 2) < (3 + Q(11, 5)) / 2 and Q(11, 5) ** 2 < 5
    # Three-element periods and all longer periods.
    assert max(2 * Q(r, 3) * (1 - Q(r, 3)) * Q(3, 2) for r in range(4)) == Q(2, 3)
    assert Q(1, 2) * Q(4, 3) == Q(2, 3)


def permute(x, p):
    y = list(x)
    for i, j in enumerate(p):
        y[j] = x[i]
    return tuple(y)


def diff(x, y):
    return tuple(a - b for a, b in zip(x, y))


def commutators():
    p = (1, 2, 0, 3, 4)
    q = (3, 1, 2, 4, 0)
    # Check the linear double-difference map on the standard basis.
    for i in range(5):
        x = tuple(int(i == j) for j in range(5))
        y = diff(x, permute(x, p))
        r = x[0] - x[2]
        assert diff(y, permute(y, q)) == (r, 0, 0, -r, 0)


def even_conditioning():
    # Independent small instance of the conditional average on A_5.
    n = 5
    group = [
        p
        for p in permutations(range(n))
        if sum(p[i] > p[j] for i, j in combinations(range(n), 2)) % 2 == 0
    ]
    assert len(group) == 60
    for i, j, k, l in product(range(n), repeat=4):
        if i != k and j != l:
            assert sum(p[i] == j and p[k] == l for p in group) == 3


def example():
    P = [(1, 7, 5), (3, 7, 11), (1, 3, 125)]
    assert gcd(*(k for u, v, k in P)) == 1
    assert all(gcd(u, v) == 1 and len({0, u % 3, v % 3}) < 3 for u, v, k in P)
    assert 2 * 8 <= 3 * 7
    sums = [sum(choice) for choice in product(*((0, k * u, k * v) for u, v, k in P))]
    assert len(set(sums)) == len(sums) == 27 and max(sums) == 487


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    arithmetic()
    commutators()
    even_conditioning()
    example()
    print(
        "Constants, two-column differences, A5 conditioning and the 27-term example passed."
    )
