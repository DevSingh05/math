"""Strict endpoint checks for the two scalar shifts and the revised threshold.

The program uses sampling.py and fixed.py from the existing checks folder.
All decimal inputs are exact.
"""
from fractions import Fraction
from pathlib import Path
import sys
folder = Path(__file__).resolve().parent
sys.path.insert(0, str(folder))
from sampling import I, T, log2, normal_tail, require


def certify():
    s, e, c = map(I, ('.007828', '.000010636', '.000010639'))
    l, w, k = map(I, ('.996166', '2.053778', '.360202'))
    eta, xi, m, r, g, tau = map(I, ('2.804379', '.198705', '.869301', '.377119', '.231741', '1.571467'))
    z, b, b2, v, v2 = map(I, ('1.1', '1.47', '1.72', '.151', '.31215'))
    beta, hi_rate, high_field = map(I, ('.273349', '.622756', '.43457'))
    y = I('.000010637')/s
    one, zero = I(1), I(0)

    def t(a):
        if a.u == a.l == 0:
            return zero
        return T(s*a)/s
    E, C = e/s, c/s
    H = t(one)-C
    require(0 < E.l <= E.u < g.l < k.l < 1 < z.l < b.l < b2.l < H.l, 'order')
    require(0 < beta.l < 1 and 0 < high_field.l < 1, 'shifted field')
    require(0 < y.l <= y.u < v.l < v2.l < l.l < 1 < tau.l < w.l and (s*w).u < 1 and (s*H).u < 1, 'box')
    require(0 < r.l < hi_rate.l < 1 and 0 < m.l < 1 and min(eta.l,xi.l,c.l) > 0, 'weights')

    def d(a):
        return a*log2(a)+(one/s-a)*log2((1-s*a)/(1-s))

    def intercept(u):
        return -u-t(-u) if u.u<0 else u

    def slope(u):
        return -t(-u) if u.u<0 else t(u)

    def P(u):
        return (C+E+slope(u))/(H-E)

    def F(a,u):
        return a-1+C+intercept(u)-P(u)*(H-a)-d(a)

    require(y.u < r.l and t(y).u < (C+E).l,'small field')
    require(F(one,zero).u<0, 'zero weight fails')
    gain = t(one)-t(hi_rate)
    lam = ((1+xi)*d(E)+eta*(1-r))/(1-E)
    L0 = P(-y)
    high = d(tau)/(tau-1)
    budgets = [1-eta*(d(l)/(1-l)+high+L0),
               hi_rate-r-(t(hi_rate)-t(r))*(w-tau)/(w-l),
               hi_rate-r+high*(w-1)-d(w), eta*gain-t(w)+t(one), t(r)-C-E, C+E-t(y), F(one,-y), 1-r-d(g)]
    for charge in [1-E+L0*(g-E),
                   1-E+(t(high_field)+C+E)*(g-E)/(H-E)-(1-m)*(1-g)]:
        budgets.append(w-1-eta*(charge-1+r))

    exterior = [lam*(1-k)-(1+xi)*d(k)-eta*(1-r),
                (lam-1)*(1-k)-(1+xi+eta)*d(k)]

    # The second parameter on the shared sites uses the actual shift.
    shared_one, shared_zero, other, contracted = [], [], [], []
    for lo, hi, f, u, uj, field in [
        (one, z, -y, -y, beta, -y),
        (z, b, -y, one, one, high_field),
        (b, b2, v, one, one, high_field),
        (b2, H, v2, one, one, high_field),
    ]:
        for a in (lo,hi):
            M = F(a,f)+xi*F(a,u)-lam*(a-1)
            J = M+1-intercept(f)+xi*(intercept(uj)-intercept(u))
            shared_one.append(J+eta*(a+C-1+r-t(r)))
            shared_zero.append(J+eta*(a-E-1+r)-t(l)+slope(f)-xi*(slope(uj)-slope(u)))
            other.append(M+eta*m*(a-1))
            contracted.append(F(a,field)-m*(a-1))
    for label, tests in [('Budgets', budgets), ('Exterior', exterior),
                         ('Shared ones', shared_one), ('Shared zeros', shared_zero),
                         ('Other positions', other), ('Contracted region', contracted)]:
        floor = min(item.l for item in tests)
        require(floor > Fraction('.0000001'), label)
        print(label, 'strict margin', float(floor))
    R = I(*normal_tail())
    G = s+(2*e-c-T(e))/3
    B = s-c-T(s*H)
    require(0 < R.l <= R.u < s.l and G.l > B.u, 'rates')
    value = (G-(s+63*R)/32)/(G-B)
    require(Fraction('.23822879042828') < value.l <= value.u < Fraction('.23822879042833'), 'lower estimate')
    print('0.23822879042828 < sufficient expression < 0.23822879042833')


if __name__ == '__main__':
    certify()
