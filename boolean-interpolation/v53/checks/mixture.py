"""Rational interval certificate for averaging two cutoffs."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from sampling import I, T, log2, normal_tail, require


def certify():
    s, e, c, low, omega = map(I, ('.007828', '.000010361', '.000010364',
                                  '.000010362', '.27455'))
    E, C, y = e/s, c/s, low/s
    one = I(1)
    z, b, b2 = map(I, ('1.1', '1.356877', '1.694687'))

    def t(a):
        return T(s*a)/s

    H = t(one)-C
    require(0 < E.l < y.l < 1 < z.l < b.l < b2.l < H.l and (s*H).u < 1, 'levels')
    require(c.l > 0 and 0 < omega.l < 1, 'weights')

    def d(a):
        return a*log2(a)+(one/s-a)*log2((1-s*a)/(1-s))

    def slope(v):
        return -t(-v) if v.u < 0 else t(v)

    def intercept(v):
        return -v-t(-v) if v.u < 0 else v

    def P(v):
        return (C+E+slope(v))/(H-E)

    def F(a, v):
        return a-1+C+intercept(v)-P(v)*(H-a)-d(a)

    def test(label, values):
        margin = min(q.l for q in values)
        require(margin > Q('.0000001'), label)
        print(label, 'strict margin', float(margin))

    def profile(row):
        l,w,k,eta,v2,r,m,g,tau,r1,u,v = map(I,row)
        require(E.u < g.l < k.l < 1 and 0 < y.u < v.l < v2.l < l.l < 1, 'fields')
        require(1 < tau.l < w.l and (s*w).u < 1, 'box')
        require(0 < y.u < r.l < r1.l < 1 and 0 < m.l < 1 and 0 < u.l < 1
                and eta.l > 0, 'coefficients')
        lam = (d(E)+eta*(1-r))/(1-E)
        high = d(tau)/(tau-1)
        budgets = [1-eta*(d(l)/(1-l)+high+P(-y)),
                   r1-r-(t(r1)-t(r))*(w-tau)/(w-l),
                   r1-r+high*(w-1)-d(w), eta*(t(one)-t(r1))-t(w)+t(one),
                   t(r)-C-E, C+E-t(y), F(one,-y), 1-r-d(g)]
        for charge in (1-E+P(-y)*(g-E), 1-E+P(u)*(g-E)-(1-m)*(1-g)):
            budgets.append(w-1-eta*(charge-1+r))
        inside = []
        for lo, hi, f, u3 in [(one,z,-y,-y),(z,b,-y,u),(b,b2,v,u),(b2,H,v2,u)]:
            for a in (lo,hi):
                M = F(a,f)-lam*(a-1)
                J = M+1-intercept(f)
                inside.append((J+eta*(a+C-1+r-t(r)),
                               J+eta*(a-E-1+r)-t(l)+slope(f),
                               M+eta*m*(a-1)))
                budgets.append(F(a,u3)-m*(a-1))
        test('Separate checks at k='+row[2],budgets)
        def B(q):
            return lam*(1-q)-d(q)-eta*(1-r)
        def V(q):
            return (lam-1)*(1-q)-(1+eta)*d(q)
        return inside,k,B,V

    A1,k1,B1,V1 = profile(('.991915','1.990536','.313992','3.157053','.371707',
                            '.315076','.885195','.20366','1.49242','.560765','.450597','.184098'))
    A2,k2,B2,V2 = profile(('.996179','2.024747','.3942','2.461436','.316345',
                            '.407225','.871474','.246259','1.666597','.582024','.436819','.184116'))
    require(k1.u < k2.l, 'cut order')
    def mix(x,y):
        return omega*x+(1-omega)*y
    test('Joint interior',[mix(x,y) for a,b in zip(A1,A2) for x,y in product(a,b)])
    test('Joint exterior',[mix(B1(k1), B2(k1)),mix(V1(k1), B2(k1)),
                           mix(V1(k2), B2(k2)),mix(V1(k2), V2(k2))])
    require(B2(k2).u < 0 and V1(k1).u < 0,'separate exterior tests fail')
    R = I(*normal_tail())
    G = s+(2*e-c-T(e))/3
    bad = s-c-T(s*H)
    require(0 < R.l <= R.u < s.l and G.l > bad.u,'rates')
    value = (G-(s+63*R)/32)/(G-bad)
    require(Q('.23822888133660') < value.l <= value.u < Q('.23822888133665'),'density')
    print('0.23822888133660 < sufficient expression < 0.23822888133665')


if __name__ == '__main__':
    certify()
