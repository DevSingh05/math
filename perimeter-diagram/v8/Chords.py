"""Seven comparisons for the longest chord. All intervals are positive."""

from fractions import Fraction as F
from math import isqrt


class I:
    def __init__(self, lo, hi=None):
        self.l = F(lo)
        self.r = self.l if hi is None else F(hi)
        if not 0 <= self.l <= self.r:
            raise ArithmeticError((self.l, self.r))

    def __add__(x, y):
        return I(x.l + y.l, x.r + y.r)

    def __sub__(x, y):
        return I(x.l - y.r, x.r - y.l)

    def __mul__(x, y):
        return I(x.l * y.l, x.r * y.r)

    def __truediv__(x, y):
        return I(x.l / y.r, x.r / y.l)


one, two = I(1), I(2)


def root(x):
    d = 10**14
    return I(F(isqrt(x.l * d**2 // 1), d), F(1 + isqrt(x.r * d**2 // 1), d))


def complement(u):
    return root(one - u * u)


def verify(row):
    tl, tr, first, second, loss = map(F, row.split())
    radius = root(I("3/4") - I(tr)) - (I("1/2") - I(tr)) / root(I(3))
    a = one / (two * radius)  # sine
    z = root((one + complement(a)) / two)  # sine
    m = two * a * a - one  # cosine
    k = radius / (one - I(tr))

    def slope(q):
        return one - k * q / complement(k * complement(q))

    base = slope(complement(a))
    h = slope(complement(z)) / base
    j = slope(m) / base
    p = radius / (one - I(tl))
    b = one / (two * (one - I(tl)))
    cost1 = two * (one - h) / (one - h / two)
    cost2 = two * (one - j)
    lower = two * p * z / (one + complement(p * z))
    lower = lower * (a * b + complement(a) * complement(b))
    if not (cost1.r < first < loss < lower.l and cost2.r < second < loss):
        raise ArithmeticError(row)
    print("Passed", row)


for row in (
    "0 .25 .318 .324 .431",
    ".25 .30 .522 .537 .652",
    ".30 .32 .625 .645 .718",
    ".32 .33 .681 .704 .746",
    ".33 1/3 .701 .724 .763",
    "1/3 .337 .723 .747 .766",
    ".337 .34 .741 .766 .771",
):
    verify(row)
