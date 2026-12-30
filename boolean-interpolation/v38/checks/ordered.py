"""Rational interval certificate for two nested maximizers."""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from sampling import I, T, log2, normal_tail, require


def certify():
    s, e, c, low, omega = map(I, ('.007828', '.000010301', '.000010304',
                                  '.000010302', '.182653'))
    E, C, y = e/s, c/s, low/s
    one = I(1)
    z, b, b2 = map(I, ('1.1', '1.281613', '1.655724'))

    transfer = I('.012281')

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
        balance = 1-eta*(d(l)/(1-l)+high+P(-y))
        budgets = [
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
        return inside,k,B,V,l,w,balance

    A1,k1,B1,V1,l1,w1,L1 = profile(('.964424','1.650591','.207585','4.635991',
                      '.708133','.14165','.923371','.136322','1.307898','.266071','.488946','.451472'))
    A2,k2,B2,V2,l2,w2,L2 = profile(('.964428','2.049165','.342954','2.848765',
                      '.303151','.351945','.893557','.220061','1.508251','.630272','.459008','.155872'))
    require(k1.u < k2.l and l1.u < l2.l and w1.u < w2.l,'nesting')
    require(L1.u < 0 and transfer.l>0,'first balance needs a transfer')
    test('Rank balances',[omega*L1+transfer,(1-omega)*L2-transfer])
    def mix(x,y):
        return omega*x+(1-omega)*y
    interior = []
    for row1,row2 in zip(A1,A2):
        for i,j in [(0,0),(1,1),(2,0),(2,1),(2,2)]:
            fee = transfer*(1-l1) if i==2 and j!=2 else I(0)
            interior.append(mix(row1[i],row2[j])-fee)
    test('Interior',interior)
    test('Exterior',[mix(B1(k1), B2(k1)),mix(V1(k1),B2(k1))-transfer*(1-k1),
                     mix(V1(k2),B2(k2))-transfer*(1-k2),mix(V1(k2),V2(k2))])
    require(any(mix(row1[1],row2[2]).u < 0 for row1,row2 in zip(A1,A2)),
            'excluded interior branch fails')
    R = I(*normal_tail())
    G = s+(2*e-c-T(e))/3
    bad = s-c-T(s*H)
    require(0 < R.l <= R.u < s.l and G.l > bad.u,'rates')
    value = (G-(s+63*R)/32)/(G-bad)
    require(Q('.23822890117063') < value.l <= value.u < Q('.23822890117069'),'density')
    print('0.23822890117063 < sufficient expression < 0.23822890117069')


if __name__ == '__main__':
    certify()
