"""Rational verification of the two thinned selector comparisons."""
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
C = Q('2.58294e-15')
H = Q('1.30e-17')
Xmax = Q('1.10e-17')
M = Q('3.42')
j0, j1 = Q('3.90'), Q('3.97')
mid = Q('3.935')
C1 = Q('2.52587e-15')
assert d < mid < 4 and 0 < j1 < 4
weights = (41,216,27,272,27,216,41)
assert all(sum(Fraction(i,6)**j*w for i,w in enumerate(weights))==Fraction(840,j+1) for j in range(8))
assert Xmax < H and 0 < j0 < 4
gap = Q('1.00004')*cdf(-d-4)-H
assert 0 < gap
assert gap*pdf(4)*exponential((4-j0)*(4-j0)/2)/j0/(cdf(-d)-cdf(-4)) < C < 4*K
assert gap*pdf(4)*exponential((4-j1)*(4-j1)/2)/j1/(cdf(-d)-cdf(-4)) < C1 < 4*K
assert Q('7.832')*cdf(Q('-7.832')) < pdf('7.832') < Q('7.96')*cdf(Q('-7.832'))
xstar=Q('7.79')
alpha=pdf(xstar)/cdf(-xstar)
K0=Q('1.00004')*cdf(-xstar)*exponential(alpha*(xstar-8))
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

# Bound the two outside portions of a translated normal density.
boost=Q('2.12')
clip=Q('4.5')
residual=Q('4e-22')
def spread_bound(r,c,M,V,end):
    rho=root(2*r*r)
    xi=root(1-2*r*r)
    mu=clip*rho
    last=Q(0)
    previous=Q(1)
    for i in range(125,-1,-1):
        t=Q(i)/50
        x=pdf(t)/cdf(t)
        h=x/xi
        low=exponential(-x*t-x*x/2)*cdf(t)
        assert h>last
        val=1/(1+boost*last)
        if i==125:
            # For 0 <= h' <= h use a fixed larger domain in the
            # centered coordinate T-ell and convexity in h'.
            high=exponential(h*(mu-c)+x*x/2)*cdf((mu+h+x*xi-M)/xi)
        else:
            # Uniform upper bound on the high tail throughout [last,h].
            assert mu>c or mu<c
            lin=(h if mu>c else last)*(mu-c)
            high=exponential(lin-last*last*(1-xi*xi/2))*cdf((mu+x*xi-M)/xi)
            assert previous+high<val
        assert low+high<val-boost*(h-last)*val*val
        previous,last=low,h
        if last>V:break
    assert last>V
    # Negative scores beyond the clipping point.
    shift=rho*V
    missed=K0*exponential(alpha*(4-end+r*V))
    assert shift<clip and c>0 and M>c+h
    assert shift*missed*exponential(shift*clip)*pdf(clip)/(clip*(clip-shift))<residual

grid=2000
count=98*grid//1000
assert S%grid==0 and grid%1000==0
def weighted(b,p,h):
    # Integral of (1+boost*t)*exp(-b*t-p*t^2) on [0,h].
    assert p>0
    q=root(2*p)
    base=exponential(b*b/(4*p))*(cdf(h*q+b/q)-cdf(b/q))/(normalizer*q)
    return base+boost*(1-exponential(-b*h-p*h*h)-b*base)/(2*p)

def integrate(func,lo,hi):
    parts=1+(hi-lo).hi*100//S
    step=(hi-lo)/parts
    assert Q(0)<step<Q('.01')
    return step/840*sum(w*func(lo+step*Fraction(6*j+i,6))
                 for j in range(parts) for i,w in enumerate(weights))

def tilt(n,before,rr,cc,cap,aa,bb):
    end=d-Q(before)/1000
    span=Q(n)/1000
    r,c,Mcut=Q(rr)/1000,Q(cc)/100,Q(cap)/100
    V=span/r
    a=Q(aa)
    beta=Q(bb)
    p=c+Q('7.96')*r
    v=c+Q('7.72')*r
    T=cdf(-v)
    fv=pdf(v)
    assert a>Q('15.92')*r+c+fv-v*T-boost
    assert 0<r<Q('.08') and 0<c<Mcut-V<Mcut<6
    assert end-span>Q('3.72') and end+4<Q('7.832')
    assert v>0 and V<Q('.59')
    spread_bound(r,c,Mcut,V,end)
    # A lower bound on the second derivative, over the whole interval.
    for i in range(600):
        h=V*Box(interval(Fraction(i,600)).lo,interval(Fraction(i+1,600)).hi)
        P=exponential(-p*h-h*h/2)
        U=exponential(-v*h-h*h/2)
        R1=-(p+h)*P+U*((v+h)*T-fv)
        R2=((p+h)*(p+h)-1)*P+U*((1-(v+h)*(v+h))*T+(v+h)*fv)
        assert 2*boost*R1+(1+boost*h)*R2 > -4*beta

    # Checks used to bound the analytic extensions on the quadrature disks.
    radius=Q('.16')
    assert V+radius<Q('.75') and -1<a<0 and 0<beta<Q('1.3')
    assert -1<a+c<1 and 0<c<1 and Mcut<4
    assert end+r*(c-radius)>Q('3.79')
    assert end+r*(c-radius)>Q('3.8')
    assert a+c-V-radius>-2 and a+c+radius<2
    # The three coefficients b in weighted() have Re b > -2 after
    # cancellation on the first piece. Moving limits have |b|<2.
    assert Q('.75')*(1+boost*Q('.75'))*exponential(Q('1.5')+Q('2.8')*Q('.75')*Q('.75')) < 44
    s2=1-r*r
    s1=root(s2)
    sd=r/s1
    assert normalizer*exponential(radius*radius/2)<Q('.41')
    assert cdf(Q('-7.8'))*exponential(radius*radius*r*r/(2*s2))<Q('1e-14')
    assert exponential(radius*radius/(2*s2))*(H+K*exponential(Q('1.6')/s2))<Q('1e-14')
    assert 4*44*Q('.41')*2*Q('1e-14') < Q('2e-12')
    assert 2*(6-c+V)<20

    def deficit(y,x):
        m=y/s2
        def P(b,t):
            return exponential(b*(4-m)+Q(b)*Q(b)/2*sd*sd)*cdf((t-m)/sd+b*sd)
        return ((H-x)*(1-P(0,d))+K0*P(alpha,d)
             +C*(P(j0,mid)-P(j0,d)-exponential(j0*(4-mid))*(P(0,mid)-P(0,d)))
             +C1*(P(j1,4)-P(j1,mid)-P(0,4)+P(0,mid)
                                +(exponential(j1*(4-mid))-1)*(P(0,mid)-P(0,d))))
    low=beta+Q('.5')
    high=low+1
    den=weighted(a+c,low,V)
    factor=V*exponential(-a*V-beta*V*V)/den
    def value(u,i,x):
        m=(V,Mcut-u,Q(0))[i]
        coeff=weighted(a+c,low,m)-weighted(a+u,low,V)
        if i>0:
            coeff+=weighted(a+c+u-Mcut,high,V)-weighted(a+c+u-Mcut,high,m)
        y=end+r*u
        return pdf(u)*coeff*(cdf(-(y+4)/s1)-deficit(y,x))
    error=Q('4e-11')*Q(Fraction(1,32)**8)/Q('.96')
    omitted=V*(1+boost*V)*exponential(V)*cdf(-6)*(H+K*exponential(8*(4-end-6*r)/s2))
    subtract=residual*weighted(a,beta,V)+error+omitted
    def gain(x):
        knots=(c,Mcut-V,Mcut,Q(6))
        v=sum(integrate(lambda u:value(u,i,x),knots[i],knots[i+1]) for i in range(3))
        return (v-subtract)/den
    def mass(h):
        return (weighted(a+c-Mcut,beta+1,h)-weighted(a,beta,h))/den
    cells=[]
    length=n*grid//1000
    for j in range(length):
        cells.append((before*grid//1000+j,rr,mass(V*(j+1)/length)-mass(V*j/length)))
    return gain,factor,cells

def charges(cells):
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
    first=tilt(39,28,67,75,345,'-.254','1.215')
    last=tilt(28,0,53,11,345,'-.974','.858')
    print('Spreading and derivative bounds verified.',flush=True)
    def initial(x):
        return panel(d-Q('.098'),d-Q('.067'),Q('.077'),Q('1.60'),x)
    score,_,rate=initial(Q(0))
    scores=[score,initial(Xmax)[0]]
    cells=[]
    start=67*grid//1000
    for j in range(start,count):
        w=(M-Q('1.60'))*exponential(-rate*(j-start)/grid)*(1-exponential(-rate/grid))/(2*Q('.077')*rate)
        cells.append((j,77,w))
    for gain,factor,add in (first,last):
        scores=[val*factor+gain(x) for val,x in zip(scores,(Q(0),Xmax))]
        cells=[(j,rr,w*factor) for j,rr,w in cells]+add
    slope=(scores[1]-scores[0])/Xmax
    j,jp=charges(cells)
    print('Intercept',scores[0],'response',slope,flush=True)
    print('Mass',j,'corner coefficient',jp,flush=True)
    assert scores[0]>Q('9.87e-18') and slope>Q('.0985')
    assert j<Q('3.25') and jp<Q('.4166')
