"""Rational verification of the terminal selector inequality."""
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
C = Q('2.58570e-15')
H = Q('1.04e-17')
Xmax = Q('9e-18')
M = Q('3.60')
j0, j1 = Q('3.90'), Q('3.97')
mid = Q('3.935')
C1 = Q('2.52858e-15')
assert d < mid < 4 and 0 < j1 < 4
cases = [(20,80,200),(15,80,175),(15,80,155),(12,78,135),
         (12,74,120),(10,70,100),(3,66,85)]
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

    def value(y, i):
        # Integrate the linear and constant parts of the clipped weight.
        low = (y-right)/r if i>0 else cut
        high = (y-left)/r if i<4 else 6
        weight = Q(0)
        if i<3:
            a,b = low+rate*r, (high if i<2 else M)+rate*r
            weight = pdf(a)-pdf(b) - (cut+rate*r)*(cdf(b)-cdf(a))
        if i>1:
            a,b = (low if i>2 else M)+rate*r,high+rate*r
            weight += (M-cut)*(cdf(b)-cdf(a))
        weight *= exponential(rate*(y-right)+rate*rate*r*r/2)
        return weight*(cdf(-(y+4)/s)-deficit(y))

    knots = (left+r*cut,right+r*cut,left+M*r,right+M*r,left+6*r,right+6*r)
    total = Q(0)
    count = 0
    for i in range(5):
        a,b = knots[i],knots[i+1]
        assert b>a
        parts = 1 + (b-a).hi*625//S
        step = (b-a)/parts
        assert step<Q('.0016')
        for j in range(parts):
            subsum = sum(w*value(a+step*Fraction(6*j+l,6),i)
                         for l,w in enumerate(weights))
            total += step*subsum/840
            count += 7

    assert knots[5]-knots[0] < Q('.5')
    assert knots[0]-Q('.02')>Q('3.7')
    assert cdf(Q('-7.7'))*exponential(Q('.0004')/2/s2) < Q('1e-14')
    assert exponential(Q('.0004')/(2*r*r*s2))*(H+K*exponential(Q('2.4')/s2))<Q('1e-14')
    assert Q('.02')/r<Q('.4')
    assert 7*7*normalizer*exponential(Q('.08')+Q('.44')) < 40
    error = Q('1e-12')*Q(Fraction('.04')**8)/Q('.96')
    tail = (right-left)*(M-cut)*cdf(-6)*(H+K*exponential(8*(4-left-6*r)/s2))
    assert left < right and right.hi <= d.lo
    return (total-error-tail)/(2*r),exponential(-rate*(right-left)),rate


r=Q('.056')
c=Q('.10')
Mcut=Q('3.75')
span=Q('.040')
V=span/r
a=Q('15.92')*r+c+Q('.1871')
k2=Fraction('.077')
s2=1-r*r
s1=root(s2)
sd=r/s1
Y=Q('6')
v0=c+Q('7.78')*r
assert pdf(v0)-v0*cdf(-v0)<Q('.1871')
assert 0<c<Mcut-V<Mcut<Y and 0<V<Q('.72')
assert d-span>Q('3.78') and d+4<Q('7.832')
p=c+Q('7.96')*r
assert p+V < Q('1.73')
assert 4*Q(k2)>1-p*p-v0*(pdf(v0)-v0*cdf(-v0))-cdf(-v0)
# Compare the third derivatives using concavity of f on the positive axis.
def f(t):return t*(3-t*t)
for t in [p,p+V]:
    assert f(t)*exponential(-(p-v0)*V)>((v0+V)*(v0+V)-1)*pdf(v0)+2*cdf(-v0)

# Bounds on closed disks used for the terminal quadrature.
Rdisk = Q('.25')
assert V+Rdisk < Q('.97')
assert a+c<Q('1.28') and a+c+Rdisk<Q('1.53')
assert Q('.97')*(exponential(Q('1.28')+Q('.577'))
    +exponential(Q('1.53')+Q('1.577')))+2 < 40
assert d+r*(c-Rdisk)>Q('3.82') and r*Rdisk<Q('.01401')
assert normalizer*exponential(Rdisk*Rdisk/2)<Q('.42')
assert exponential(Rdisk*Rdisk/2)<Q('1.1')
assert exponential(Rdisk*Rdisk/(2*s2))*(H+K*exponential(Q('1.44')/s2))<Q('3.08e-15')
assert cdf(Q('-7.82'))*exponential((r*Rdisk)*(r*Rdisk)/(2*s2))<Q('1e-14')
assert exponential(a*Rdisk+Q(k2)*Rdisk*Rdisk)<Q('1.4')
assert exponential(c*Rdisk+Rdisk*Rdisk/2)<Q('1.1')
assert exponential((Mcut-c)*Q('.97')+Rdisk*Rdisk)*cdf(-Mcut)<1
assert K*exponential(8*(4-d+r*Q('.97')))<Q('5e-15')
assert Q('1.4')*(Q('1.1')*Q('1.1')+1)*Q('5e-15')<Q('1e-12')
assert 40*Q('.42')*2*Q('1e-14')<Q('1e-12') and 2*(Y-c+V)<20

def loss(y,x):
    m=y/s2
    def P(b,t):
        return exponential(b*(4-m)+Q(b)*Q(b)/2*sd*sd)*cdf((t-m)/sd+b*sd)
    return ((H-x)*(1-P(0,d))+K0*P(alpha,d)
            +C*(P(j0,mid)-P(j0,d)-exponential(j0*(4-mid))*(P(0,mid)-P(0,d)))
            +C1*(P(j1,4)-P(j1,mid)-P(0,4)+P(0,mid)
                                            +(exponential(j1*(4-mid))-1)*(P(0,mid)-P(0,d))))

def I(b,p,h):
    # integral from 0 to h of exponential(-b*t - p*t*t)
    q=root(Q(2*p))
    return exponential(b*b/(4*p))*(cdf(h*q+b/q)-cdf(b/q))/(normalizer*q)
den=I(a+c,k2+Fraction(1,2),V)

def value(u,i,x):
    mid=[V,Mcut-u,Q(0)][i]
    j=(I(a+c,k2+Fraction(1,2),mid)+I(a+c+u-Mcut,k2+Fraction(3,2),V)-I(a+c+u-Mcut,k2+Fraction(3,2),mid)-I(a+u,k2+Fraction(1,2),V))
    y=d+r*u
    return pdf(u)*j*(cdf(-(y+4)/s1)-loss(y,x))

def integrate(func,lo,hi):
    parts=1+(hi-lo).hi*50//S
    step=(hi-lo)/parts
    assert step<Q('.02')
    return step/840*sum(w*func(lo+step*Fraction(6*j+i,6)) for j in range(parts) for i,w in enumerate(weights))

def W(h):
    return exponential(-a*h-Q(k2)*h*h)

def tail(h):
    # Corrective cost for t>Mcut
    scaled=W(h)*exponential(-c*h-h*h/2)
    factor = scaled*cdf(h-Mcut) - W(h)*exponential(h*(Mcut-c-h))*cdf(-Mcut)
    return factor*K0*exponential(alpha*(4-d+r*h))

def terminal(x):
    knots=(c,Mcut-V,Mcut,Y)
    v=sum(integrate(lambda u:value(u,i,x),knots[i],knots[i+1]) for i in range(3))
    # Cauchy on radius .25, uniform absolute bounds 1e-12 on both integrands.
    qerror=Q('2e-11')*Q(Fraction('.04')**8)/Q('.96')
    terr=V*cdf(-Y)*(H+K*exponential(8*(4-d-Y*r)/s2))
    return (v-integrate(tail,Q(0),V)-qerror-terr)/den

# Each triple records the z-cell, selector size in thousandths,
# and the total positive integration weight on the cell.
grid=2000
count=127*grid//1000
nlast=40*grid//1000
assert span.lo==span.hi==S*nlast//grid and S%grid==0

def prefix(x):
    i=count
    score=Q(0)
    cells=[]
    for n,rr,l in cases:
        new=max(nlast,i-n*grid//1000)
        if new==i:break
        z,end=d-Q(i)/grid,d-Q(new)/grid
        rt,cut=Q(rr)/1000,Q(l)/100
        gain,factor,rate=panel(z,end,rt,cut,x)
        score=score*factor+gain
        cells=[(j,q,w*factor) for j,q,w in cells]
        for j in range(new,i):
            w=(M-cut)*exponential(-rate*(j-new)/grid)*(1-exponential(-rate/grid))/(2*rt*rate)
            cells.append((j,rr,w))
        i=new
    assert i==nlast
    return score,cells

def charges(cells):
    scale=V*W(V)/den
    cells=[(j,q,w*scale) for j,q,w in cells]
    def cumulative(h):
        return I(a+c-Mcut,k2+1,h)-I(a,k2,h)
    for j in range(nlast):
        w=(cumulative(V*(j+1)/nlast)-cumulative(V*j/nlast))/den
        cells.append((j,56,w))
    assert r.lo==r.hi==56*S//1000
    assert sorted(i for i,_,_ in cells)==list(range(count))
    assert all(w>0 for _,_,w in cells)
    total=sum(w for _,_,w in cells)
    b=cdf(-d)
    assert root(Q(2))/root(1-Q('.08')*Q('.08')/2)<Q('1.417')
    assert Q('1.417')*normalizer<Q('.566')

    @lru_cache(None)
    def common(m):
        return pdf(d-Q(m+2)/(2*grid))
    @lru_cache(None)
    def decay(rr,m):
        u=Q(max(0,m-1))/grid/(Q('1.417')*Q(rr)/1000)
        return Q('.566')*Q(rr)/1000*(pdf(u)-u*cdf(-u))/normalizer
    mx=Q(0)
    for j in range(count):
        lower=d-Q(j+1)/grid
        cst=sum(w*common(i+j)*decay(rr,abs(i-j)) for i,rr,w in cells)
        cst/=b*(1-cdf(-lower)/Q('.001'))
        if cst.hi>mx.hi:mx=cst
    return total,mx+total*Q('6e-11')/b

if __name__=='__main__':
    score,cells=prefix(Q(0))
    w0=score*V*W(V)/den+terminal(Q(0))
    j,jp=charges(cells)
    print("Intercept",w0,"weights",j,jp,flush=True)
    w1=prefix(Xmax)[0]*V*W(V)/den+terminal(Xmax)
    rate=(w1-w0)/Xmax
    print("Response",rate)
    assert w0>Q('8.147e-18') and rate>Q('.082')
    assert j<Q('3.10') and jp<Q('.424')
