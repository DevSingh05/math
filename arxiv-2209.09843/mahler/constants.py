"""Exact rational checks for the analytic inequalities and printed thresholds."""

from fractions import Fraction as F
from math import isqrt


def root_bound(x):
    d = 10**24
    m = isqrt(x.numerator * d * d // x.denominator)
    return F(m, d), F(m + 1, d)


def verify():
    c0 = 1 + F(1748, 8000)
    l, h = root_bound(c0 * c0 - 1)
    assert F(1914734, 10**6) < c0 + l < c0 + h < F(1914735, 10**6)
    lo, hi = root_bound(F(13))
    c = (1 + root_bound(265 + 8 * lo)[0]) / 16
    C = (1 + root_bound(265 + 8 * hi)[1]) / 16
    assert F(1668337, 10**6) < c + root_bound(c * c - 1)[0]
    assert C + root_bound(C * C - 1)[1] < F(1668338, 10**6)
    assert 8 * (C - 1) < F(11, 10)
    assert 14 < 6 + 2 * c * lo < 6 + 2 * C * hi < 15
    assert F(105) * F(10, 11) ** 17 > 3 > 4 * C * C - 3
    assert (1 + root_bound(F(17))[0]) ** 3 > 128
    print("Both thresholds and the rational bounds in the elementary argument passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions")
    verify()
