"""Rational interval checks of the affine response on twelve selector intervals."""
from decimal import Decimal, getcontext
from fractions import Fraction
from functools import lru_cache
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions.")

S = 10**65
getcontext().prec = 46


class Box:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        assert lo <= hi
        self.lo, self.hi = lo, hi

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __add__(self, other):
        other = interval(other)
        return Box(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-interval(other))

    def __rsub__(self, other):
        return interval(other) + (-self)

    def __mul__(self, other):
        other = interval(other)
        products = (self.lo*other.lo, self.lo*other.hi,
                    self.hi*other.lo, self.hi*other.hi)
        return Box(min(products)//S, -(-max(products)//S))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = interval(other)
        assert other.lo > 0
        return self * Box(S*S//other.hi, -(-S*S//other.lo))

    def __rtruediv__(self, other):
        return interval(other) / self

    def __lt__(self, other):
        return self.hi < interval(other).lo

    def __gt__(self, other):
        return self.lo > interval(other).hi

    def __repr__(self):
        return f"[{Decimal(self.lo)/S}, {Decimal(self.hi)/S}]"


def interval(value):
    if isinstance(value, Box):
        return value
    if isinstance(value, int):
        return Box(value*S, value*S)
    assert isinstance(value, (Fraction, str))
    v = Fraction(value)*S
    return Box(v//1, -(-v//1))


def root(x):
    return Box(isqrt(x.lo*S), isqrt(x.hi*S)+1)


def atan(n):
    # The angles arctan(1/2) and arctan(1/3) sum to pi/4.
    p = sum(Fraction((-1)**k, n**(2*k+1)*(2*k+1)) for k in range(120))
    return Box(interval(p).lo, interval(p+Fraction(1, 241*n**241)).hi)


normalizer = 1/root(8*(atan(2)+atan(3)))


def exponential(x):
    x = interval(x)
    if x.lo < 0:
        if x.hi <= 0:
            return 1/exponential(-x)
        return Box(exponential(Box(x.lo, x.lo)).lo,
                   exponential(Box(x.hi, x.hi)).hi)
    assert x.hi < 64*S
    # Positive Taylor terms after division by 64. The tail is
    # smaller than the last retained term, since later ratios are <1/61.
    a = b = low = high = S
    for j in range(1, 61):
        den = j*64*S
        a = a*x.lo//den
        b = -(-b*x.hi//den)
        low += a
        high += b
    y = Box(low, high+b)
    for i in range(6):
        y = y*y
    return y


@lru_cache(None)
def normal(lo, hi):
    # Phi(x)-1/2 = phi(x) sum_{j>=0} x^(2j+1)/(2j+1)!!,
    # obtained by the ODE y'=1+xy for y=(Phi(x)-1/2)/phi(x).
    if hi < 0:
        p, f = normal(-hi, -lo)
        return 1-p, f
    if lo < 0:
        p, f = normal(0, max(-lo, hi))
        return Box(S-p.hi, p.hi), f
    assert 0 <= lo <= hi <= 9*S
    xx = Box(lo,hi)*Box(lo,hi)
    f = normalizer*exponential(-xx/2)
    a = low = lo
    b = high = hi
    terms = 180 if hi > 5*S else 110
    for j in range(1, terms+1):
        den = (2*j+1)*S
        a = a*xx.lo//den
        b = -(-b*xx.hi//den)
        low += a
        high += b
    # Every remaining ratio is <= 81/363 or 25/223, so tail < b.
    return interval(".5")+f*Box(low, high+b), f


def cdf(x):
    x = interval(x)
    return normal(x.lo,x.hi)[0]


def pdf(x):
    x = interval(x)
    return normal(x.lo,x.hi)[1]


Q = interval
d = Q('3.8312')
K = Q('7e-16')
C = Q('2.58837e-15')
H = Q('8.95e-18')
Xmax = Q('7.5e-18')
M = Q('4.6')
j0, j1 = Q('3.90'), Q('3.97')
mid = Q('3.935')
C1 = Q('2.53118e-15')
assert d < mid < 4 and 0 < j1 < 4
cases = [(20,80,200),(15,80,175), (15,80,155), (12,78,135), (12,74,120),
         (10,70,100), (10,66,85), (8,63,70), (7,60,60),
         (7,58,45), (6,56,30), (5,53,20)]
weights = (41,216,27,272,27,216,41)
assert all(sum(Fraction(i,6)**j*w for i,w in enumerate(weights))==Fraction(840,j+1) for j in range(8))
assert Xmax < H and 0 < j0 < 4
gap = Q('1.00003')*cdf(-d-4)-H
assert 0 < gap
assert gap*pdf(4)*exponential((4-j0)*(4-j0)/2)/j0/(cdf(-d)-cdf(-4)) < C < 4*K
assert gap*pdf(4)*exponential((4-j1)*(4-j1)/2)/j1/(cdf(-d)-cdf(-4)) < C1 < 4*K
assert Q('7.832')*cdf(Q('-7.832')) < pdf('7.832') < Q('7.96')*cdf(Q('-7.832'))
xstar=Q('7.79')
alpha=pdf(xstar)/cdf(-xstar)
K0=Q('1.00003')*cdf(-xstar)*exponential(alpha*(xstar-8))
assert 7 < alpha < 8 and K0 < K and K0*exponential(56)>2


def panel(left, right, r, cut, excess):
    s2 = 1-r*r
    s = root(s2)
    sd = r/s
    x = cut+Q('7.832')*r
    rate = Q('7.96')+(pdf(x)-x*cdf(-x))/(2*r)
    assert 0 < rate < 11
    assert left > Q('3.70') and right < Q('3.832')
    assert r > Q('.052') and r.hi <= Q('.08').lo and 0 < cut < M
    def deficit(y):
        m = y/s2
        def P(b, t):
            return exponential(b*(4-m)+Q(b)*Q(b)/2*sd*sd)*cdf((t-m)/sd+b*sd)
        return ((H-excess)*(1-P(0,d))+K0*P(alpha,d)
                +C*(P(j0,mid)-P(j0,d)-exponential(j0*(4-mid))*(P(0,mid)-P(0,d)))
                +C1*(P(j1,4)-P(j1,mid)-P(0,4)+P(0,mid)
                     +(exponential(j1*(4-mid))-1)*(P(0,mid)-P(0,d))))

    def value(y, low_moves, high_moves):
        l = (y-right)/r if low_moves else cut
        h = (y-left)/r if high_moves else M
        a,b = l+rate*r, h+rate*r
        weight = pdf(a)-pdf(b) - (cut+rate*r)*(cdf(b)-cdf(a))
        weight *= exponential(rate*(y-right)+rate*rate*r*r/2)
        return weight*(cdf(-(y+4)/s)-deficit(y))

    knots = (left+r*cut,right+r*cut,left+M*r,right+M*r)
    total = Q(0)
    count = 0
    for i in range(3):
        a,b = knots[i],knots[i+1]
        assert b>a
        parts = 1 + (b-a).hi*625//S
        step = (b-a)/parts
        assert step<Q('.0016')
        for j in range(parts):
            subsum = sum(w*value(a+step*Fraction(6*j+l,6),i>0,i<2)
                         for l,w in enumerate(weights))
            total += step*subsum/840
            count += 7

    assert knots[3]-knots[0] < Q('.5')
    assert knots[0]-Q('.02')>Q('3.7')
    assert cdf(Q('-7.7'))*exponential(Q('.0004')/2/s2) < Q('1e-14')
    assert exponential(Q('.0004')/(2*r*r*s2))*(H+K*exponential(Q('2.4')/s2))<Q('1e-14')
    assert Q('.02')/r<Q('.4')
    assert 6*6*normalizer*exponential(Q('.08')+Q('.44')) < 30
    error = Q('1e-12')*Q(Fraction('.04')**8)/Q('.96')
    tail = (right-left)*(M-cut)*cdf(-M)*(H+K*exponential(8*(4-left-M*r)/s2))
    assert left < right and right.hi <= d.lo
    e=(M-cut)*(1-exponential(-rate*(right-left)))/(2*r*rate)
    penalty=Q(".566")*r*pdf(left)/(cdf(-d)*(1-cdf(-left)/Q(".001")))
    return (total-error-tail)/(2*r),exponential(-rate*(right-left)), e, e*penalty,count

def check(excess):
    left=d-Q('.127')
    out=Q(0)
    a=b=Q(0)
    for n,r,t in cases:
        right=left+Q(n)/1000
        gain,factor,extra,slope,count=panel(left,right,Q(r)/1000,Q(t)/100,excess)
        out=factor*out+gain
        a=a*factor+extra
        b=b*factor+slope
        print(n,r,t,count,out,flush=True)
        left=right
    assert left.lo==d.lo==left.hi
    assert a<Q('2.08') and b<Q('.426')
    print('tail and slope coefficient',a,b)
    return out

if __name__=='__main__':
    g0=check(Q(0))
    g1=check(Xmax)
    print('response',(g1-g0)/Xmax)
    assert g0>Q('6.874e-18') and (g1-g0)/Xmax>Q('.063')
