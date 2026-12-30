"""Rational endpoint tests for the comparison with nested sampling flags.

Run with python3 -IB checks/nested.py alongside sampling.py and fixed.py.
The decimals in the input table are exact.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from sampling import I, T as positive_T, log2, normal_tail, require


def certify():
    s, e, c = map(I, ('.0078277', '.000011234', '.00001130'))
    l, w, k, eta, xi = map(I, ('.958', '2.007', '.29556', '2.812', '.6264'))
    z, b, v, r, m, g, tau = map(I, ('1.0147', '1.5', '.35', '.3562', '.90155', '.091', '1.501'))
    def t(x):
        return I(0) if x.l == x.u == 0 else positive_T(s*x)/s
    E, C = e/s, c/s
    H = t(I(1))-C
    require(0<E.l<=E.u<g.l<k.l<1<z.l<b.l<H.l, 'rate ordering')
    require(0<v.l<l.l<1<tau.l<w.l and (s*w).u<1 and (s*H).u<1, 'rank ranges')
    require(c.l>0 and 0<m.l<1 and 0<r.l<1 and min(eta.l,xi.l)>0, 'coefficients')
    def d(a):
        x = s*a
        return (x*log2(a)+(1-x)*log2((1-x)/(1-s)))/s
    def F(a,y):
        return a-1+C+y-(t(y)+C+E)*(H-a)/(H-E)-d(a)
    low = d(l)/(1-l)
    high = d(tau)/(tau-1)
    slope = (C+E)/(H-E)
    gamma = (t(w)-t(I(1)))/(H-E)
    lam = ((1+xi)*d(E)+eta*(1-r))/(1-E)
    j0 = t(I(1))-t(r)-1+r
    def G(x):
        return 1-r-(t(I(1))-t(r))*(w-x)/(w-l)
    charges = [d(g), 1+C+slope*(g-E),
               1+C+(t(I(1))+C+E)*(g-E)/(H-E)-(1-m)*(1-g)]
    budgets = [1-eta*(low+high+slope), G(tau), G(w)+high*(w-1)-d(w),
               eta*(t(r)-C-E)-t(l), F(I(1),I(0))]
    budgets.extend(w-1-eta*(cost-1+r) for cost in charges)
    inside = []
    for a, f, u in ((I(1),0,0), (z,0,0), (z,0,1), (b,0,1), (b,v,1), (H,v,1)):
        y = I(0) if f == 0 else v
        x = I(u)
        value = F(a,y)+xi*F(a,x)-lam*(a-1)
        inside += [value+1-y+eta*(a-H+j0), value+eta*m*(a-1), F(a,x)-m*(a-1)]
    exterior = [lam*(1-k)-(1+xi)*d(k)-gamma*(k-E)-eta*(1-r),
                (lam-1)*(1-k)-(1+xi+eta)*d(k)]
    for label, tests in [('Budgets',budgets), ('Interior',inside), ('Exterior',exterior)]:
        minimum = min(tst.l for tst in tests)
        require(minimum > Q('0.00000030'), label)
        print(label, 'minimum strict margin',float(minimum))
    R = I(*normal_tail())
    mean = s+(2*e-positive_T(e)-c)/3
    bad = s-c-positive_T(s*H)
    require(0 < R.l <= R.u < s.l and mean.l>bad.u, 'stopping rate')
    value = (mean-(s+63*R)/32)/(mean-bad)
    require(Q('0.23822857160463') < value.l <= value.u < Q('0.23822857160468'), 'density')
    print('0.23822857160463 < sufficient expression < 0.23822857160468')


if __name__ == '__main__':
    certify()
