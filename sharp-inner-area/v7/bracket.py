"""Certified decimal brackets for the Cheeger threshold via rational intervals."""
from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

M = 10**25


def outward(x):
    return Q(x * M // 1, M), Q(-(-x * M // 1), M)


def interval(x):
    return x if isinstance(x, Box) else Box(Q(x))


class Box:
    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        self.lo, self.hi = outward(lo)[0], outward(hi)[1]
        assert self.lo <= self.hi

    def __add__(self, b):
        b = interval(b)
        return Box(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return b + (-self)

    def __mul__(self, b):
        b = interval(b)
        vals = [x*y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return Box(min(vals), max(vals))

    __rmul__ = __mul__

    def __truediv__(self, b):
        b = interval(b)
        assert b.lo > 0
        return self * Box(1/b.hi, 1/b.lo)

    def __rtruediv__(self, b):
        return interval(b) / self

    def root(self):
        assert self.lo >= 0
        low = isqrt(self.lo * M**2 // 1)
        high = isqrt(self.hi * M**2 // 1) + 1
        return Box(Q(low, M), Q(high, M))

    def bounds(self, digits=17):
        d = 10**digits
        return f'[{self.lo*d//1}, {-(-self.hi*d//1)}] / {d}'


def arcsin(x):
    # t_(j+1)/t_j = ((2j+1)^2 / ((2j+2)(2j+3))) x^2 < x^2.
    assert x.lo >= 0 and x.hi < 1
    acc, term = interval(0), x
    for j in range(70):
        acc = acc + term
        term = term * x * x * Q((2*j+1)**2, (2*j+2)*(2*j+3))
    tail = term/(1-x*x)
    return acc + Box(0, tail.hi)


def boundary(t):
    half = interval(Q(1, 2))
    s = 1 - interval(t)
    x = half / s
    y = 1 - x
    u, v = (1-x*x).root(), (1-y*y).root()
    sine, cosine = x*v+y*u, u*v-x*y
    radius = half / sine
    # At a = alpha, b = pi - 2a we have R sin a = 1/2, R sin b = cos a.
    xa = (s*s - half*half).root() - radius*cosine
    xb = (s*s - cosine*cosine).root() - radius*(2*sine*sine-1)
    pi = 6*arcsin(half)
    area = s*s*(pi - 2*arcsin(x) - arcsin(cosine/s)) - xa - cosine*xb
    return radius, area - pi*t*t


left, right = Q('0.23109125973'), Q('0.23109125975')
r1, w1 = boundary(left)
r2, w2 = boundary(right)
assert w1.lo > 0 and w2.hi < 0 and r2.hi < r1.lo
assert Q('0.57149580470') < r2.lo < r1.hi < Q('0.57149580471')
print('Left threshold test', left, 'W in', w1.bounds(), 'radius in', r1.bounds())
print('Right threshold test', right, 'W in', w2.bounds(), 'radius in', r2.bounds())
print('0.23109125973 < t_dagger < 0.23109125975')
print('0.57149580470 < R_dagger < 0.57149580471')

# Endpoint of the proved near-disk Cheeger interval.
q = interval(Q(33,125))
s = q + Q(1,2)
t = 1-s
x = interval(Q(951,2000))
r = (s*s-4*q*q*x*x).root()+q*x/interval(3).root()-q*(1-x*x).root()
pi = 6*arcsin(interval(Q(1,2)))
residual = q*q*(pi-6*arcsin(x))+3*s*s*arcsin(2*q*x/s)-6*q*x*r-pi*t*t
assert r.lo>Q(2809,5000) and residual.hi < -Q(47,10**6)
print('Near-disk radius in',r.bounds(),'area residual in',residual.bounds())


# Two examples at fixed radii. Signed residuals are computed at t=1/h.
half = interval(Q(1, 2))
root3 = interval(3).root()


def terminal(R,t):
    s = 1-t
    ca = (1-half*half/(R*R)).root()
    xa = (s*s-half*half).root()-R*ca
    xb = (s*s-ca*ca).root()-R*(1/(2*R*R)-1)
    return s*s*(pi-2*arcsin(half/s)-arcsin(ca/s))-xa-ca*xb


def near(R,t):
    s = 1-t
    q = half-t
    def error(x):
        return (s*s-4*q*q*x*x).root()+q*x/root3-q*(1-x*x).root()-R
    left, right = Q(0), Q(951,2000)
    assert error(interval(left)).hi < 0 < error(interval(right)).lo
    for _ in range(55):
        u = (left+right)/2
        if error(interval(u)).lo > 0:
            right=u
        else:
            left=u
    x = Box(left,right)
    assert error(interval(left)).hi < 0 < error(interval(right)).lo
    return q*q*(pi-6*arcsin(x))+3*s*s*arcsin(2*q*x/s)-6*q*x*R


def tangent(R,u):
    # N is the un-eroded maximum area. B and P use the Reuleaux triangle.
    s = 1-u
    a = pi/6-arcsin((1-3*R*R).root())
    sa = root3*R/2-root3*(1-3*R*R).root()/2
    N = pi/4+3*a/2-3*R*sa
    B = N-(pi-root3)/2+terminal(1/root3,u)
    x = half/s
    P = s*(2*pi-6*arcsin(x))
    g = 2*(P/s+6*x/(1-x*x).root())*B-P*P
    assert (B-pi*u*u).lo>0
    return g, (2*(pi*B).root()+P)/(2*B+u*P)


for rad, function, bound, u0, u1, old in [
    ('.56',near,422222265,'.04314277145','.04314277146',417806387),
    ('.572',terminal,433231107,'.22104044965','.22104044966',430132186)
]:
    R=interval(Q(rad))
    for delta in (0,1):
        t=interval(Q(10**8,bound+delta))
        res=function(R,t)-pi*t*t
        assert res.lo>0 if delta else res.hi<0
    lo,hi=Q(u0),Q(u1)
    assert tangent(R,interval(lo))[0].hi < 0 < tangent(R,interval(hi))[0].lo
    comparison=tangent(R,Box(lo,hi))[1]
    assert Q(old,10**8)<comparison.lo<comparison.hi<Q(old+1,10**8)
    print("R =",rad,"sharp bracket numerators",bound,bound+1,
          "tangent comparison",old,old+1,"denominator",10**8)
