"""Rational certificates and small tests for the unequal-sampling argument.

Run python3 -I checks/sampling.py from the v4 folder.
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from fixed import normal_tail, require, ln
from fractions import Fraction as F
from random import Random


def log2_bounds(a):
    """Enclose log base two by rescaling before using the atanh series."""
    a = F(a)
    b = a.numerator.bit_length() - a.denominator.bit_length()
    m = a / (F(2)**b)
    if m < 1:
        m *= 2
        b -= 1
    require(1 <= m < 2, 'range reduction')
    lo, hi = ln(m)
    x, y = ln(2)
    return b+lo/y, b+hi/x



SCALE = 10**24


class I:
    """Outward-rounded rational intervals on a decimal grid."""
    def __init__(self, x, y=None):
        x = F(x)
        y = x if y is None else F(y)
        require(x <= y, 'inverted interval')
        self.l = F((x*SCALE)//1, SCALE)
        self.u = -F((-y*SCALE)//1, SCALE)

    def __neg__(self):
        return I(-self.u, -self.l)

    def __add__(self, other):
        z = interval(other)
        return I(self.l+z.l, self.u+z.u)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-interval(other))

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        z = interval(other)
        p = [x*y for x in (self.l,self.u) for y in (z.l,z.u)]
        return I(min(p),max(p))

    __rmul__ = __mul__

    def __truediv__(self, other):
        z = interval(other)
        require(z.l > 0, 'nonpositive denominator')
        return self*I(1/z.u,1/z.l)


def interval(x):
    return x if isinstance(x,I) else I(x)


def log2(x):
    x = interval(x)
    return I(log2_bounds(x.l)[0],log2_bounds(x.u)[1])


def T(v):
    # 2^(1-v) = 2 exp(-v ln 2). Successive partial sums bracket it.
    x = v*I(*ln(2))
    require(0 < x.l and x.u < 1, 'Taylor interval')
    term = y = I(1)
    for j in range(1,17):
        term = -term*x/j
        y = y+term
    return -log2(2*I((y-term).l,y.u)-1)


def certify():
    lam, s, e, b, v0 = map(I, ('0.00541','0.0077976','0.0000085','0.00784','0.00345'))
    h, z = log2((1+lam)/(1-lam)), log2(1+lam)
    kappa = 1-z/s
    r = I(*normal_tail())
    require(0 < r.l and r.u < s.l and 0 < e.l and e.u < z.l and z.u < s.l
            and s.u < b.l and b.u < h.l and h.u < F(1,2)
            and 4*e.u < h.l and 0 < kappa.l and 8*kappa.u < 1
            and 0 < v0.l and v0.u < z.l, 'parameter ranges')
    def divergence(u):
        return u*log2(u/s)+(1-u)*log2((1-u)/(1-s))
    def endpoint(u,v):
        cost = divergence(u)+(u-s)*divergence(e)/(s-e)
        return u-z+v-(T(v)+e)*(h-u)/(h-e)-cost
    margins = (endpoint(s,v0), endpoint(b,v0), endpoint(b,z+kappa*b), endpoint(h,z+kappa*h))
    for x,lower in zip(margins, ('0.08','0.15','0.27','1.10')):
        require(x.l*10**6 > F(lower), 'endpoint comparison')
    value = (z-s/32-F(63,32)*r)/log2((1+lam)/(1-3*lam))
    require(F('0.23821863339') < value.l <= value.u < F('0.23821863340'), 'Theorem 12')
    print('Lower bounds for J at s, b, b+, h in millionths: 0.08, 0.15, 0.27, 1.10')
    print('0.23821863339 < Theorem 12 sufficient threshold < 0.23821863340')



def rank(columns, mask):
    basis = {}
    for i, col in enumerate(columns):
        if mask >> i & 1:
            while col:
                j = col.bit_length()-1
                if j not in basis:
                    basis[j] = col
                    break
                col ^= basis[j]
    return len(basis)


def check_ranks():
    cases = 0
    rng = Random(469378)
    for m, d in [(2,1), (3,1), (3,2)]:
        n = 1 << m
        mon = [a for a in range(n) if a.bit_count() <= d]
        cols = [sum(1 << j for j, a in enumerate(mon) if a & i == a)
                for i in range(n)]
        masks = range(1 << n)
        rho = [rank(cols, b) for b in masks]
        for _ in range(12):
            p = [F(rng.randrange(5), 4) for i in range(n)]
            cost = min(rho[b]+sum(p[i] for i in range(n) if not b >> i & 1) for b in masks)
            full = half_sum = F(0)
            for b in masks:
                prob = F(1)
                for i in range(n):
                    prob *= p[i] if b >> i & 1 else (1-p[i])
                full += prob*rho[b]
                for v in range(1, n):
                    left = sum(1 << i for i in range(n) if (v & i).bit_count() % 2)
                    right = (1 << n)-1-left
                    half_sum += prob*(rho[b & left]+rho[b & right])/(n-1)
            diff = 2*rank(cols,(1 << (n//2))-1)-len(mon)
            require(full <= cost <= min(len(mon), sum(p)), 'rank relaxation')
            require(0 <= half_sum-full <= diff, 'integrated variance bound')
            cases += 1
    print(cases, 'unequal probability rank checks passed')


if __name__ == '__main__':
    certify()
    check_ranks()
