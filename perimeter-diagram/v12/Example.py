"""A nine-arc example at diameter 1, circumradius 27/50, depth 1/4.

Bounds are rational. Each pair is a closed interval.
"""

from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def root(x):
    assert x >= 0
    n = 10**28
    a = isqrt(x.numerator * n * n // x.denominator)
    return Q(a, n), Q(a + 1, n)


def atan(x):
    assert 0 <= x <= Q(1, 4)
    s = sum((-1) ** j * x ** (2 * j + 1) / (2 * j + 1) for j in range(22))
    return s, s + x**45 / 45


def check():
    t, R = Q(1, 4), Q(27, 50)
    d = 1 - 2 * t
    B, r = (1 - t) / d, (1 - t - R) / d
    assert B == Q(3, 2) and r == Q(21, 50)
    b, b1 = root(Q(1, 3))
    # 1 - cos(1/5) >= (1/5)^2/2 - (1/5)^4/24.
    assert 0 < R - t - d * b1 and R - t - d * b < d * t / (1 - t) * (
        Q(1, 50) - Q(1, 15000)
    )
    w, w1 = r + b, r + b1
    # The cosine formula from Corollary 10.2.
    u = w - (1 - w * w) / (2 * (B - w1))
    u1 = w1 - (1 - w1 * w1) / (2 * (B - w))
    assert 0 < u <= u1 < 1
    s, s1 = root(1 - u1 * u1)[0], root(1 - u * u)[1]
    c, c1 = atan(s / u1)[0], atan(s1 / u)[1]
    E = atan(s / root(B * B - s * s)[1])[0]
    E1 = atan(s1 / root(B * B - s1 * s1)[0])[1]
    assert 0 < E <= E1 < c <= c1 < Q(1, 5)
    a, a1 = atan(Q(1, 5))
    h, h1 = atan(Q(1, 239))
    pi, pi1 = 16 * a - 4 * h1, 16 * a1 - 4 * h
    lo = d * (pi - 6 * (c1 - B * E))
    hi = d * (pi1 - 6 * (c - B * E1))
    assert Q("1.57024074057462") < lo <= hi < Q("1.57024074057463")
    print("1.57024074057462 < N(27/50, 1/4) < 1.57024074057463")


if __name__ == "__main__":
    check()
