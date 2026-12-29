"""Integer and rational checks for biased interpolation and two rank inequalities."""
from fractions import Fraction as F
from pathlib import Path
from functools import lru_cache
from decimal import Decimal as D, localcontext
import sys

checks = Path(__file__).resolve().parent
sys.path.insert(0, str(checks))
import attain
import walk


def check(ok, name):
    if not ok:
        raise ArithmeticError(name)


def verify_reward():
    # Reuse the verified list construction of Section 33.
    L, m = attain.LENGTHS, tuple(attain.masses())
    attain.verify(attain.panels(), L, m)
    a, S = attain.A, attain.S
    c = F('3.67e-8')
    e32 = F(attain.exponential(-32,1)[0], S)
    # Machin's formula with 8 terms in arctan and one-term correction.
    def arctan(t):
        left = sum(F((-1)**j,(2*j+1)*t**(2*j+1)) for j in range(8))
        return left, left+F(1,17*t**17)
    l,u = arctan(5)
    r,v = arctan(239)
    check(16*l-4*v>F('3.14') and 2*(16*u-4*r)<F('2.507')**2, 'pi')
    log2 = sum(F(2,(2*j+1)*3**(2*j+1)) for j in range(5))
    check(F('3.14')*log2*(1-4*c*c)>F('2.17'), 'entropy')
    check(c*c < F('2.17')*e32*F(8,65)/F('2.507'), 'Mills')
    # For r=exp(-8L), G(r)=8 c exp(16) r^(3/2).
    reward = sum(size*attain.exponential(16*a-12*length,a)[0]
                 for size,length in zip(m,L))
    gain = 8*c*reward/(S*attain.D)
    check(F('4.25753e-24')<gain<F('4.258e-24'),'intensity gain')
    # The cumulative mass estimate of Section 33.1 gives the crude bound
    # P_* <= (8/7) log(3) exp(-28) < 1e-12. Here log(3) < 6/5.
    check(F(8,7)*F(6,5)*F(attain.exponential(-28,1)[1],S)<F('1e-12'),
          'old supremum')
    eta_gain = (1-F('1e-12'))*gain*(1-gain/2)
    eta = F('3.03007204323e-17')+eta_gain
    (p,upper_p), _ = walk.width_precision()
    decrease = p*eta_gain/32
    upper = upper_p*(1-1/(32*(1-eta)))
    check(eta_gain>F('4.25753e-24'),'available fraction gain')
    check(eta>F('3.03007246898e-17'),'available fraction')
    check(decrease>F('3.27231e-26'),'decrease')
    check(upper<F('.23826376374314656056814913748'),'upper bound')
    with localcontext() as ctx:
        ctx.prec = 45
        for name, value in [('intensity gain',gain), ('fraction gain',eta_gain),
                            ('available fraction',eta), ('decrease',decrease), ('upper',upper)]:
            print(name, D(value.numerator)/D(value.denominator))


def subsets(mask):
    z = mask
    while True:
        yield z
        if not z:
            break
        z = (z-1) & mask


def test_shortening():
    # Enumerate every chain empty <= P <= E of downsets on at most three
    # variables, every subset F of E and every degree 0 through n.
    count = 0
    for n in range(1,4):
        N = 1<<n
        full = (1<<N)-1
        order = sorted(range(N),key=lambda x:(x.bit_count(),x))
        mon = [sum(1<<x for x in range(N) if x&k==k) for k in range(N)]
        def is_down(mask):
            return all(mask>>k&1 or not mask&mon[k] for k in range(N))
        ideals = [E for E in range(full+1) if is_down(E)]
        @lru_cache(None)
        def standard(mask):
            rows = {}
            out = 0
            for k in order:
                value = mon[k]&mask
                while value:
                    h = value.bit_length()
                    if h not in rows:
                        rows[h]=value
                        out |= 1<<k
                        break
                    value ^= rows[h]
            return out
        for d in range(n+1):
            low = sum(1<<k for k in order if k.bit_count()<=d)
            high = sum(1<<k for k in order if k.bit_count()>=n-d)
            def rk(mask):
                return (standard(mask)&low).bit_count()
            def dual(mask):
                return (standard(mask)&~high).bit_count()
            for E in ideals:
                for F in subsets(E):
                    shortened = rk((full^E)|F)-rk(full^E)
                    check(shortened==F.bit_count()-dual(E)+dual(E^F),'shortening')
                    for P in ideals:
                        if P&~E:
                            continue
                        primal = reverse = 0
                        for prev,cur in ((0,P),(P,E)):
                            part = F & (cur^prev)
                            small = standard(prev|part)
                            big = standard(cur^part)
                            check(prev&~small==prev&~big==0 and (small|big)&~cur==0,
                                  'standard monomial containment')
                            primal += ((small^prev)&low).bit_count()
                            reverse += ((cur^big)&high).bit_count()
                        check(rk(F)>=primal and shortened>=reverse,'two contractions')
                        count += 1
    print('Nested support tests', count)


if __name__=='__main__':
    test_shortening()
    verify_reward()
