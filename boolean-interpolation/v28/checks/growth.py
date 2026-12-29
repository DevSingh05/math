"""Certify the optimized Gaussian opposite-layer comparison by rational arithmetic."""
from fractions import Fraction as F
from math import isqrt

def require(test):
    if not test:
        raise ArithmeticError("Gaussian interval check")


def atan_bounds(q):
    x = F(1, q)
    end = sum((-1)**i * x**(2*i+1) / (2*i+1) for i in range(60))
    return end, end + x**121 / 121


def exp_bounds(u):
    require(u >= 0)
    t = p = F(1)
    for i in range(1, 202):
        t *= -u / i
        p += t
    return p, p - t


def integral(x):
    require(0 < x <= 8)
    t = p = x
    for i in range(1, 202):
        t *= -x*x*(2*i-1)/(2*i*(2*i+1))
        p += t
    return p, p - t


a0, a1 = atan_bounds(5)
b0, b1 = atan_bounds(239)
pi0, pi1 = 16*a0-4*b1, 16*a1-4*b0
s = 10**60
c0 = F(isqrt(int(pi0*s*s/2)), s)
c1 = c0 + F(1,s)
require(c0*c0 <= pi0/2 < pi1/2 < c1*c1)
l4, h4 = integral(F(4))


def tail_bounds(x):
    l, h = integral(x)
    require(0 < l <= h < c0)
    return (c0-h)/(2*c1), (c1-l)/(2*c0)


def bounds(v):
    # W = (q'/D') D - q, where q = Phi(v-8), D = Phi(v-4)-Phi(-4).
    r0, r1 = tail_bounds(F(4))
    q0, q1 = tail_bounds(8-v)
    a, b = integral(4-v)
    d0, d1 = (l4-b)/(2*c1), (h4-a)/(2*c0)
    u0, u1 = exp_bounds(24-4*v)
    require(0 < d0 <= d1 and 0 < q0 <= q1 and 0 < u0 <= u1)
    return (u0*d0-q1, u1*d1-q0), (2*r0*q0/d1, 2*r1*q1/d0), (2*r0*u0, 2*r1*u1)


v0 = F(17254775308145, 10**14)
v1 = v0 + F(1, 10**14)
w0, _, tangent0 = bounds(v0)
w1, _, _ = bounds(v1)
require(w0[1] < 0 < w1[0])
v = F(172548, 10**6)
_, val, _ = bounds(v)
require(F(47684108834439, 10**28) < tangent0[0])
require(F(4768410883448, 10**27) < val[0] <= val[1] < F(4768410883449, 10**27))
for u, target in [(F(1,6), F(478,10**17)), (F(17,100), F(4769,10**18))]:
    require(bounds(u)[1][1] < target)
print("0.17254775308145 < optimal v < 0.17254775308146")
print("4.7684108834439e-15 < minimum <= value at v=0.172548 < 4.768410883449e-15")
print("Both earlier rational thresholds verified.")
