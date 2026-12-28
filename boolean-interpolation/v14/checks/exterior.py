"""Strict endpoint checks for the cancellation on exterior positions.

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
    s, e, c = map(I, ('.007828', '.00001066', '.000010725'))
    l, w, k = map(I, ('.99628', '2.0762', '.34087'))
    eta, xi, m, r, g, tau = map(I, ('2.94351', '.24243', '.89056', '.35196', '.220732', '1.53772'))
    z, b, v, beta, hi_rate, high_field = map(I, ('1.09', '1.53062', '.28952', '.14006', '.632926', '.45591'))
    one, zero = I(1), I(0)

    def t(a):
        if a.u == a.l == 0:
            return zero
        return T(s*a)/s
    E, C = e/s, c/s
    H = t(one)-C
    require(0 < E.l <= E.u < g.l < k.l < 1 < z.l < b.l < H.l, 'order')
    require(0 < beta.l < 1 and 0 < high_field.l < 1, 'shifted field')
    require(0 < v.l < l.l < 1 < tau.l < w.l and (s*w).u < 1 and (s*H).u < 1, 'box')
    require(0 < r.l < hi_rate.l < 1 and 0 < m.l < 1 and min(eta.l,xi.l,c.l) > 0, 'weights')

    def d(a):
        return a*log2(a)+(one/s-a)*log2((1-s*a)/(1-s))

    def F(a,u):
        return a-1+C+u-(t(u)+C+E)*(H-a)/(H-E)-d(a)

    gain = t(one)-t(hi_rate)
    lam = ((1+xi)*d(E)+eta*(1-r))/(1-E)
    L0 = (C+E)/(H-E)
    high = d(tau)/(tau-1)
    budgets = [1-eta*(d(l)/(1-l)+high+L0),
               hi_rate-r-(t(hi_rate)-t(r))*(w-tau)/(w-l),
               hi_rate-r+high*(w-1)-d(w), eta*gain-t(w)+t(one), t(r)-C-E, F(one,zero)]
    for charge in [d(g)+1-hi_rate, 1-E+L0*(g-E),
                   1-E+(t(high_field)+C+E)*(g-E)/(H-E)-(1-m)*(1-g)]:
        budgets.append(w-1-eta*(charge-1+r))

    exterior = [lam*(1-k)-(1+xi)*d(k)-eta*(1-r),
                (lam-1)*(1-k)-(1+xi+eta)*d(k)]

    # Each interval specifies the two comparison weights, the extra
    # weight on shared positions and the field after contraction.
    shared_one, shared_zero, other, contracted = [], [], [], []
    for lo, hi, f, u, bump, field in [
        (one, z, zero, zero, beta, zero),
        (z, b, zero, one, zero, high_field),
        (b, H, v, one, zero, high_field),
    ]:
        for a in (lo,hi):
            M = F(a,f)+xi*F(a,u)-lam*(a-1)
            J = M+1-f+xi*bump
            shared_one.append(J+eta*(a+C-1+r-t(r)))
            shared_zero.append(J+eta*(a-E-1+r)-t(l)+t(f)-xi*(t(u+bump)-t(u)))
            other.append(M+eta*m*(a-1))
            contracted.append(F(a,field)-m*(a-1))
    for label, tests in [('Budgets', budgets), ('Exterior', exterior),
                         ('Shared ones', shared_one), ('Shared zeros', shared_zero),
                         ('Other positions', other), ('Contracted region', contracted)]:
        floor = min(item.l for item in tests)
        require(floor > Fraction('.0000004'), label)
        print(label, 'strict margin', float(floor))
    R = I(*normal_tail())
    G = s+(2*e-c-T(e))/3
    B = s-c-T(s*H)
    require(0 < R.l <= R.u < s.l and G.l > B.u, 'rates')
    value = (G-(s+63*R)/32)/(G-B)
    require(Fraction('.23822876200539') < value.l <= value.u < Fraction('.23822876200542'), 'lower estimate')
    print('0.23822876200539 < sufficient expression < 0.23822876200542')


if __name__ == '__main__':
    certify()
