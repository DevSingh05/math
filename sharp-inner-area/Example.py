"""Rational bounds at diameter 1 and circumradius 27/50.

Run with Python 3.10 or newer. The analytic proof supplies the area
formulas, their monotonicity and the Cheeger area criterion. The four
decimal targets are tested by enclosing residuals at reciprocal depths.
"""
from fractions import Fraction as F
from math import factorial, isqrt

if not __debug__:
    raise SystemExit("Assertions must be enabled.")


class Interval:
    def __init__(self, lo, hi=None):
        self.lo = F(lo)
        self.hi = self.lo if hi is None else F(hi)
        assert self.lo <= self.hi

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, b):
        b = box(b)
        return Interval(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-box(b))

    def __rsub__(self, b):
        return box(b) + (-self)

    def __mul__(self, b):
        b = box(b)
        values = [x*y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return Interval(min(values), max(values))

    __rmul__ = __mul__

    def __truediv__(self, b):
        b = box(b)
        assert b.lo > 0
        return self * Interval(1/b.hi, 1/b.lo)


def box(x):
    return x if isinstance(x, Interval) else Interval(x)


def sqrt(x):
    x = box(x)
    assert x.lo >= 0
    scale = 10**28

    def floor_scaled(a):
        return isqrt(a.numerator*scale**2 // a.denominator)

    return Interval(F(floor_scaled(x.lo), scale), F(floor_scaled(x.hi)+1, scale))


def series(x, odd, atan=False):
    # Enclose by alternating sums ending at terms 19 and 20, numbered from 0.
    assert 0 <= x <= (1 if atan else F(6, 5))
    def term(k):
        p = 2*k + odd
        return (-1)**k*x**p/(p if atan else factorial(p))
    low = sum(term(k) for k in range(20))
    return Interval(low, low+term(20))


def sin(x):
    a = box(x)
    return Interval(series(a.lo, 1).lo, series(a.hi, 1).hi)


def cos(x):
    a = box(x)
    return Interval(series(a.hi, 0).lo, series(a.lo, 0).hi)


# Machin's formula
pi = 16*series(F(1, 5), 1, True) - 4*series(F(1, 239), 1, True)
assert 3 < pi.lo < pi.hi < 4
r3 = sqrt(3)
R = F(27, 50)


def bracket(center, increasing):
    # Both signs certify the bracket independently of how it was found.
    x = F(center)
    a = Interval(x-F(1, 10**14), x+F(1, 10**14))
    assert increasing(a.lo).hi < 0 < increasing(a.hi).lo
    return a


def sharp(h, angle):
    t = 1/F(h)
    q, s = F(1, 2)-t, 1-t
    m = s/2
    def radius_error(x):
        v = m*sin(x)
        return s*cos(x)+v/r3-sqrt(q*q-v*v)-R
    e = bracket(angle, radius_error)
    assert 0 < e.lo < e.hi < F(21, 100)
    # Bisection to enclose arcsin over the complete interval for e.
    y = m*sin(e)/q
    lo, hi = F(0), F(1, 2)
    assert 0 < y.lo and y.hi < sin(hi).lo
    for _ in range(50):
        mid = (lo+hi)/2
        v = sin(mid)
        if v.hi < y.lo:
            lo = mid
        elif v.lo > y.hi:
            hi = mid
        else:
            break
    c = Interval(lo, hi)
    assert 0 < c.lo and c.hi < pi.lo/6
    return 3*(q*q*(pi/3-2*c)+s*s*e-s*R*sin(e))-pi*t*t


def previous(h, angle, slice_angle):
    t = 1/F(h)
    D, r = 1-2*t, 1-R-t
    assert 2*r < D < 2*r3.lo*r
    a = bracket(angle, lambda x: r3*r-D*cos(x))
    b = bracket(slice_angle, lambda x: D*sin(x)-2*r)
    nonagon = 3*r3*r/2*(sqrt(D*D-3*r*r)-r)+3*D*D/2*(pi/3-a)
    strip = r*sqrt(D*D-4*r*r)+D*D/2*b
    # Both extremal candidates are feasible here. The area theorem
    # of Delyon, Henrot and Privat gives the maximum of the two.
    assert nonagon.lo > strip.hi
    return nonagon-pi*t*t


if __name__ == "__main__":
    assert sharp("4.09204221", ".20258595359192976").hi < 0
    assert sharp("4.09204222", ".20258595351907226").lo > 0
    assert previous("4.07599047", ".75247822543602121", "1.00270301686024920").hi < 0
    assert previous("4.07599048", ".75247822496559319", "1.00270301755027630").lo > 0
    print("At R = 27/50 and diameter one")
    print("Diameter and inradius relaxation in (4.07599047, 4.07599048)")
    print("Sharp minimum in (4.09204221, 4.09204222)")
