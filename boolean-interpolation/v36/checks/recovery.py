"""Rational interval certificate for four ordered comparisons."""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from sampling import I, T, log2, normal_tail, require


def certify():
    s, e, c, low = map(I, ('.007828','.000010246','.0000102466','.0000102462'))
    E, C, y = e/s, c/s, low/s
    one = I(1)
    z, b, b2 = map(I, ('1.005', '1.30785283', '1.66940376'))

    def t(a):
        return T(s*a)/s

    H = t(one)-C
    require(0 < E.l < y.l < 1 < z.l < b.l < b2.l < H.l and (s*H).u < 1, 'levels')
    require(c.l > 0, 'weights')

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
        require(margin > Q('.000000002'), label)
        print(label, 'strict margin', float(margin))

    def profile(row):
        l,w,k,eta,v2,r,m,g,tau,r1,u,v = map(I,row)
        require(E.u < g.l < k.l < 1 and 0 < y.u < v.l < v2.l < l.l < 1, 'fields')
        require(1 < tau.l < w.l and (s*w).u < 1, 'box')
        require(0 < y.u < r.l < r1.l < 1 and 0 < m.l < 1 and 0 < u.l < 1
                and eta.l > 0, 'coefficients')
        lam = (d(E)+eta*(1-r))/(1-E)
        high = d(tau)/(tau-1)
        L = d(l)/(1-l)+P(-y)
        balance = 1-eta*(L+high)
        budgets = [
                   r1-r-(t(r1)-t(r))*(w-tau)/(w-l),
                   r1-r+high*(w-1)-d(w), eta*(t(one)-t(r1))-t(w)+t(one),
                   t(r)-C-E, C+E-t(y), F(one,-y), 1-r-d(g)+L*(1-k), L, m-L]
        for charge in (1-E+P(-y)*(g-E), 1-E+P(u)*(g-E)-(1-m+L)*(1-g)):
            budgets.append(w-1-eta*(charge-1+r))
        inside = []
        for lo, hi, f, u3 in [(one,z,-y,-y),(z,b,-y,u),(b,b2,v,u),(b2,H,v2,u)]:
            for a in (lo,hi):
                M = F(a,f)-lam*(a-1)
                J = M+1-intercept(f)
                inside.append((J+eta*(a+C-1+r-t(r)),
                               J+eta*(a-E-1+r)-t(l)+slope(f),
                               M+eta*(m-L)*(a-1)))
                budgets.append(F(a,u3)-m*(a-1))
        test('Separate checks at k='+row[2],budgets)
        def B(q):
            return lam*(1-q)-d(q)-eta*(1-r)
        def V(q):
            return (lam-1+eta*L)*(1-q)-(1+eta)*d(q)
        return inside,k,B,V,l,w,balance

    # Rows give l, w, k, eta, v', r0, m, g, tau, r1, u*, v, weight, outgoing amount.
    rows = [
        ('.89371644','1.76694467','.22056098','4.13184849','.60454965','.18692666','.99637081',
         '.13042662','1.33098844','.36794166','.56280989','.36360608','.16436705','.03808867'),
        ('.96417956','1.94784144','.26850235','4.00301872','.38822978','.23803708','.92952664',
         '.16440860','1.45696092','.47343197','.49513701','.16657752','.04364451','.04990536'),
        ('.98672644','1.97688895','.30055357','3.31888680','.36643884','.29561906','.89939187',
         '.19247185','1.48292738','.53693759','.46487728','.16922492','.04804519','.05213511'),
        ('.99321158','2.04573295','.33906129','2.80510643','.30529451','.35721335','.89612552',
         '.22097175','1.52099956','.62574508','.46159739','.16883550','.74369286','.00000000'),
    ]
    wt = [I(r[12]) for r in rows]
    omega = [w/sum(wt) for w in wt]
    nu = [I(0)]+[I(r[13]) for r in rows]
    require(min(w.l for w in omega)>0 and min(n.l for n in nu)>=0
            and nu[-1].u==0,'combination')
    A,k,B,V,l,w,balances = zip(*(profile(row[:12]) for row in rows))
    require(all(seq[i].u<seq[i+1].l for seq in (k,l,w) for i in range(3)), 'nesting')
    test('Rank balances',[omega[i]*balances[i]+nu[i+1]-nu[i] for i in range(4)])
    inside, outside = [], []
    for j in range(5):
        # The first j runs use the remaining branch. Any shared runs agree on the bit.
        fee = nu[j]*(1-l[j-1]) if 0<j<4 else I(0)
        for a in range(8):
            for bit in ([0,1] if j<4 else [0]):
                inside.append(sum(omega[i]*A[i][a][2 if i<j else bit]
                                  for i in range(4))-fee)
        for ix in [j-1,j]:
            if 0<=ix<4:
                q=k[ix]
                outside.append(sum(omega[i]*(V[i] if i<j else B[i])(q)
                                   for i in range(4))-nu[j]*(1-q))
    test('Interior',inside)
    test('Exterior',outside)
    R = I(*normal_tail())
    G = s+(2*e-c-T(e))/3
    bad = s-c-T(s*H)
    require(0 < R.l <= R.u < s.l and G.l > bad.u,'rates')
    value = (G-(s+63*R)/32)/(G-bad)
    require(Q('.23822892014475') < value.l <= value.u < Q('.23822892014480'),'density')
    print('0.23822892014475 < sufficient expression < 0.23822892014480')


if __name__ == '__main__':
    certify()
