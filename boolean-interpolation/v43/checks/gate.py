"""Rational verification of the nested selectors with a second prefix interval."""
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
d = Q('3.833')
K = Q('7e-16')
C = Q('2.57933e-15')
H = Q('1.68e-17')
Xmax = Q('1.43e-17')
j0, j1 = Q('3.90'), Q('3.97')
mid = Q('3.935')
C1 = Q('2.52235e-15')
assert d < mid < 4 and 0 < j1 < 4
weights = (41,216,27,272,27,216,41)
assert all(sum(Fraction(i,6)**j*w for i,w in enumerate(weights))==Fraction(840,j+1) for j in range(8))
assert Xmax < H and 0 < j0 < 4
gap = Q('1.00005')*cdf(-d-4)-H
assert 0 < gap
assert gap*pdf(4)*exponential((4-j0)*(4-j0)/2)/j0/(cdf(-d)-cdf(-4)) < C < 4*K
assert gap*pdf(4)*exponential((4-j1)*(4-j1)/2)/j1/(cdf(-d)-cdf(-4)) < C1 < 4*K
assert Q('7.834')*cdf(Q('-7.834')) < pdf('7.834') < Q('7.96')*cdf(Q('-7.834'))
xstar=Q('7.79')
alpha=pdf(xstar)/cdf(-xstar)
K0=Q('1.00005')*cdf(-xstar)*exponential(alpha*(xstar-8))
assert 7 < alpha < 8 and K0 < K and K0*exponential(56)>2


residual = Q("1e-21")
grid = 4000
count = 92*grid//1000
assert S%grid == 0 and grid%1000 == 0
def poly(coeff,x):
    y=Q(0)
    for c in reversed(coeff):
        y=y*x+c
    return y

def deriv(coeff):
    return [i*c for i,c in enumerate(coeff) if i]

def product(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c

def uniform(a,b,i,n):
    return Box((a+(b-a)*i/n).lo,(a+(b-a)*(i+1)/n).hi)

def spread_bound(r,c,M,V,end,coef,R,aa,bb):
    rho=root(2*r*r)
    xi=root(1-2*r*r)
    assert xi>Q(".99") and 0<c<Q("1.06") and V<Q(".90") and M>c+V
    # Bilinear interpolation of the complete multiplier.
    lo,hi=-10*rho,Q("4.5")*rho
    assert lo>Q("-1") and hi<Q(".47")
    assert hi<c or exponential((hi-c)*(hi-c)/2)<Q("1.2")
    assert Q(".9")+Q("1.0")+Q("1.06")+Q(".90")*rho*rho<Q("3")
    # Bound the pure second derivatives by 135 and 34.
    assert Q("1.2")*(10+2*6*(3+Q(".5"))+4*(10+3+Q(".31")))<135
    assert Q("1.2")*4*(1+2*Q("2.02")+Q("1.62"))<34
    nh,nu=180,120
    dh,du=V/nh,(hi-lo)/nu
    assert (135*dh*dh+34*du*du)/8<Q(".0015")
    for i in range(nh):
        h=uniform(Q(0),V,i,nh)
        assert 0<poly(coef,h)<4
        assert 0<poly(deriv(coef),h)<6
        assert -10<poly(deriv(deriv(coef)),h)<10
    # Lower bound for the saved multiplier throughout the h interval.
    gamma=r/R
    sig=root(1-2*R*R)
    assert gamma*sig>Q('.68')
    assert Q('.8')/Q('.68')<Q('1.2') and Q('.5')/(Q('.68')*Q('.68'))<Q('1.10')
    shift=gamma*V*2*R*R
    edges=[(Q(aa)+Q(bb-aa)*i/24)/100 for i in range(25)]
    assert exponential(-shift*(edges[-1]-lo/gamma+shift/2)/(sig*sig))>Q('.955')
    levels=[cdf((c-gamma*u)/root(1-gamma*gamma)) for u in edges[1:]]
    save=[]
    for j in range(nu+1):
        m=lo+(hi-lo)*j/nu
        ends=[cdf((u-m/gamma)/sig) for u in edges]
        save.append(Q('.955')*sum(z*(b-a) for z,a,b in zip(levels,ends,ends[1:])))
    for i in range(nh+1):
        h=V*i/nh
        q=poly(coef,h)
        for j in range(nu+1):
            mu=lo+(hi-lo)*j/nu
            p=cdf((c+rho*rho*h-mu)/xi)+cdf((mu+xi*xi*h-M)/xi)
            assert q*(p-save[j])*exponential(h*(mu-c)-h*h*(1+rho*rho)/2)<Q(".9985")
    shift=rho*V
    missed=K0*exponential(alpha*(4-end+r*V))
    clip=Q("4.5")
    assert shift<clip
    assert shift*(missed*exponential(shift*clip)*pdf(clip)/(clip*(clip-shift))+
                  normalizer*exponential(-50)/100)<residual

def ode_bound(V,r,c,q,W):
    p=c+Q('7.96')*r
    v=c+Q('7.72')*r
    T=cdf(-v)
    fv=pdf(v)
    W1,W2=deriv(W),deriv(deriv(W))
    def check(h):
        P=exponential(-p*h-h*h/2)
        U=exponential(-v*h-h*h/2)
        Y=P-U*T+cdf(-v-h)
        Y1=-(p+h)*P+U*((v+h)*T-fv)
        R=poly(q,h)*Y-Q('7.96')*r*h
        R1=poly(deriv(q),h)*Y+poly(q,h)*Y1-Q('7.96')*r
        value=(R-1)*poly(W,h)-h*poly(W1,h)
        slope=R1*poly(W,h)+(R-2)*poly(W1,h)-h*poly(W2,h)
        return value,slope
    def verify(lo,hi,steps):
        assert steps<20
        h=Box(lo.lo,hi.hi)
        if poly(W,h)>0:
            val,_=check(lo)
            _,slope=check(h)
            if slope>0 and (lo.hi==0 or val>0):return
            if val>0 and val+slope*(hi-lo)>0:return
        m=(lo+hi)/2
        verify(lo,m,steps+1)
        verify(m,hi,steps+1)
    verify(Q(0),V,0)

def integrate(func,lo,hi):
    parts=1+(hi-lo).hi*100//S
    step=(hi-lo)/parts
    assert Q(0)<step<Q('.01')
    return step/840*sum(w*func(lo+step*Fraction(6*j+i,6))
                 for j in range(parts) for i,w in enumerate(weights))

def tilt(n,before,rr,cc,cap,coef,coW,rr2,aa,bb):
    end=d-Q(before)/1000
    span=Q(n)/1000
    r,c,Mcut=Q(rr)/1000,Q(cc)/100,Q(cap)/100
    V=span/r
    q,W=list(map(Q,coef.split())),list(map(Q,coW.split()))
    assert q[0].lo==q[0].hi==S
    assert 0<r<Q('.08') and 0<c<Mcut-V<Mcut<6
    assert end-span>Q('3.72') and end+4<Q('7.834')
    spread_bound(r,c,Mcut,V,end,q,Q(rr2)/1000,aa,bb)
    ode_bound(V,r,c,q,W)
    print("Joint multiplier and integrating factor verified for r =",r,flush=True)
    wpoly=product(q,W)
    radius=Q(".20")
    assert V+radius<Q("1.1")
    assert end+r*(c-radius)>Q("3.8")
    assert c-V-radius>-1
    def bound(co):
        return poly([Box(max(abs(t.lo),abs(t.hi)),max(abs(t.lo),abs(t.hi))) for t in co],Q("1.1"))
    assert bound(q)*bound(W)<600
    assert Q("1.1")*600*exponential(Q("1.1")+Q(".04")+Q(".06"))<2300
    s2=1-r*r
    s1=root(s2)
    sd=r/s1
    assert normalizer*exponential(radius*radius/2)<Q('.41')
    assert cdf(Q('-7.8'))*exponential(radius*radius*r*r/(2*s2))<Q('1e-14')
    assert exponential(radius*radius/(2*s2))*(H+K*exponential(Q('1.6')/s2))<Q('1e-14')
    assert 4*2300*Q('.41')*2*Q('1e-14') < Q('8e-11')
    assert 2*(6-c)<12

    def weighted(b,p,h,co=wpoly):
        if not p:
            assert b.lo==b.hi==0
            return h*poly([w/(i+1) for i,w in enumerate(co)],h)
        y=root(Q(2)*p)
        base=exponential(b*b/(4*p))*(cdf(h*y+b/y)-cdf(b/y))/(normalizer*y)
        edge=exponential(-b*h-p*h*h)
        integrals=[base,(1-edge-b*base)/(2*p)]
        power=h
        for i in range(2,len(co)):
            integrals.append(((i-1)*integrals[-2]-b*integrals[-1]-power*edge)/(2*p))
            power*=h
        return sum(w*t for w,t in zip(co,integrals))
    def deficit(y,x,s2=s2,sd=sd):
        m=y/s2
        def P(b,t):
            return exponential(b*(4-m)+Q(b)*Q(b)/2*sd*sd)*cdf((t-m)/sd+b*sd)
        return ((H-x)*(1-P(0,d))+K0*P(alpha,d)
             +C*(P(j0,mid)-P(j0,d)-exponential(j0*(4-mid))*(P(0,mid)-P(0,d)))
             +C1*(P(j1,4)-P(j1,mid)-P(0,4)+P(0,mid)
                                +(exponential(j1*(4-mid))-1)*(P(0,mid)-P(0,d))))
    low=Q('.5')
    high=low+1
    den=weighted(c,low,V)
    factor=V*poly(W,V)/den
    def value(u,i,x):
        m=(V,Mcut-u,Q(0))[i]
        coeff=weighted(c,low,m)-weighted(u,low,V)
        if i>0:
            coeff+=weighted(c+u-Mcut,high,V)-weighted(c+u-Mcut,high,m)
        y=end+r*u
        return pdf(u)*coeff*(cdf(-(y+4)/s1)-deficit(y,x))
    error=Q('9.6e-10')*Q(Fraction(1,40)**8)/Q('.96')
    omitted=den*cdf(-6)*(H+K*exponential(8*(4-end-6*r)/s2))
    subtract=residual*weighted(Q(0),0,V)+error+omitted
    def first_gain(x):
        knots=(c,Mcut-V,Mcut,Q(6))
        v=sum(integrate(lambda u:value(u,i,x),knots[i],knots[i+1]) for i in range(3))
        return (v-subtract)/den
    def mass(h):
        return (weighted(c-Mcut,1,h)-weighted(Q(0),0,h))/den
    cells=[]
    length=n*grid//1000
    for j in range(length):
        cells.append((before*grid//1000+j,rr,mass(V*(j+1)/length)-mass(V*j/length)))
    # Apply the second prefix test after averaging over the smaller selector.
    R=Q(rr2)/1000
    rho=r/R
    xi=root(1-rho*rho)
    assert 0<r<R<Q('.0801') and rr2<=80
    s22=1-R*R
    s12=root(s22)
    sd2=R/s12
    parts=24
    edges=[(Q(aa)+Q(bb-aa)*i/parts)/100 for i in range(parts+1)]
    assert 0<edges[0]<edges[-1]<6
    assert end+R*(edges[0]-radius)>Q('3.8')
    assert cdf(Q('-7.8'))*exponential(radius*radius*R*R/(2*s22))<Q('1e-14')
    assert exponential(radius*radius/(2*s22))*(H+K*exponential(Q('1.6')/s22))<Q('1e-14')
    levels=[cdf((c-rho*u)/xi) for u in edges[1:]]
    jumps=[l-prev for l,prev in zip(levels+[Q(0)],[Q(0)]+levels)]
    assert jumps[0]>0 and all(j<0 for j in jumps[1:])
    assert c-rho*radius>0 and V*600<600
    # The positive multiplier is bounded by den on the real line.
    # On each disk the sum of absolute jumps is <2.
    assert 4*600*Q('.41')*2*Q('1e-14') < Q('2e-11')
    def B(t): return pdf(t)-t*cdf(-t)
    chord=sum(l*(B(a+Q('7.72')*R)-B(b+Q('7.72')*R))
                  for l,a,b in zip(levels,edges,edges[1:]))
    # Integral with an extra h, with the same Gaussian moment recurrence.
    def derivative_charge():
        p=weighted(c-Q('.24')*r,low,V,[Q(0)]+wpoly)
        return chord*rho*exponential(Q('7.96')*(d-end))*p
    penalty=derivative_charge()
    @lru_cache(None)
    def moment(key):
        return weighted(Box(key-100000,key+100000),low,V)
    def moment_bound(b):
        # Share a covering interval of radius 10^-60 at repeated nodes.
        key=(b.lo+50000)//100000*100000
        assert key-100000<=b.lo<=b.hi<=key+100000
        return moment(key)
    def inner(u,i):
        m=sum(j*(den-moment_bound(c+rho*(u-a)))
              for j,a in zip(jumps[:i+1],edges[:i+1]))
        y=end+R*u
        return pdf(u)*m,cdf(-(y+4)/s12),y
    def second(u,i,x):
        key=u.lo,u.hi,i
        if key not in aux_cache:aux_cache[key]=inner(u,i)
        val,prob,y=aux_cache[key]
        return val*(prob-deficit(y,x,s22,sd2))
    aux_cache={}
    omitted2=den*cdf(-6)*(H+K*exponential(8*(4-end-6*R)/s22))
    error2=Q('2.4e-10')*Q(Fraction(1,40)**8)/Q('.96')
    # Keep the final piece on the same mesh through its last complete cell.
    step=(edges[1]-edges[0]) / (1+(edges[1]-edges[0]).hi*100//S)
    meshes=(Q(6)-edges[-1]).lo//step.hi
    assert 0<step<Q('.01')
    endmesh=edges[-1]+meshes*step
    assert endmesh<6 and 6-endmesh<Q('.01')
    def gain(x):
        v=sum(integrate(lambda u:second(u,i,x),a,b)
              for i,(a,b) in enumerate(zip(edges,edges[1:])))
        v+=step/840*sum(w*second(edges[-1]+step*Fraction(6*j+i,6),parts,x)
                         for j in range(meshes) for i,w in enumerate(weights))
        v+=integrate(lambda u:second(u,parts,x),endmesh,Q(6))
        old=first_gain(x)
        aux=(v-omitted2-error2-penalty*x)/den
        print("Initial gain",old,"added gain",aux,flush=True)
        return old+aux
    def mass2(h):
        if h.hi==0:return Q(0)
        return -sum(j*weighted(c-rho*a,(1-rho*rho)/2,h) for j,a in zip(jumps,edges))/den
    prefix=[mass2(V*j/length) for j in range(length+1)]
    for j in range(length):
        cells.append((before*grid//1000+j,rr2,prefix[j+1]-prefix[j]))
    return gain,factor,cells

def charges(cells):
    assert sorted(i for i,_,_ in cells)==sorted(list(range(count))*2)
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
    first=tilt(55,37,66,102,276,'1 2.60295 -.47713 .83938',
               '1.000001 .50278 -1.783214 .246703 1.990907 -2.150863 .805866 .052375 -.08584',80,95,205)
    last=tilt(37,0,51,28,280,'1 2.59774 -.99116 1.74865',
              '1 1.354487 -.707832 -.923555 .951706 .226027 -.9841 .704927 -.180518',72,26,182)
    scores=[Q(0),Q(0)]
    cells=[]
    for gain,factor,add in (first,last):
        scores=[val*factor+gain(x) for val,x in zip(scores,(Q(0),Xmax))]
        cells=[(j,rr,w*factor) for j,rr,w in cells]+add
    slope=(scores[1]-scores[0])/Xmax
    j,jp=charges(cells)
    print('Intercept',scores[0],'response',slope,flush=True)
    print('Mass',j,'corner coefficient',jp,flush=True)
    assert scores[0]>Q('1.280e-17') and slope>Q('.105')
    assert j<Q('3.23') and jp<Q('.411')
