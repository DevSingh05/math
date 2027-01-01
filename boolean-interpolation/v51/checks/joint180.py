"""Simultaneous slope and low-fraction caps for 0 < s <= .375. Run python3 -IB."""
from functools import lru_cache
from math import isqrt, factorial
from fractions import Fraction
if not __debug__:
    raise RuntimeError("Run with assertions.")
S=10**60
def up(a,b):return -((-a)//b)
def atan(x):
    a=sum(Fraction((-1)**j,(2*j+1)*x**(2*j+1)) for j in range(60))
    return a,a+Fraction(1,121*x**121)
a,b=atan(5)
c,d=atan(239)
lo=isqrt((S*S*(8*a-2*d))//1)
hi=isqrt((S*S*(8*b-2*c))//1)+1
assert hi-lo<=2
@lru_cache(None)
def exp(x):
    assert abs(x)<=100*S
    a=abs(x)
    l=h=y=z=S
    for j in range(1,49):
        y=y*a//(256*j*S)
        z=up(z*a,256*j*S)
        l+=y; h+=z
    h+=2*up(z*a,256*49*S)
    for i in range(8):
        l=l*l//S; h=up(h*h,S)
    return (S*S//h,up(S*S,l)) if x<0 else (l,h)
def E(x):return exp(x)[1]
@lru_cache(None)
def gauss(x):
    # Bounds the unnormalized Gaussian mass above x.
    if x<0:
        l,h=gauss(-x)
        return 2*lo-h,2*hi-l
    assert x<=10*S
    l=h=y=z=x
    for j in range(1,241):
        n=x*x*(2*j-1)
        d=2*j*(2*j+1)*S*S
        y=y*n//d; z=up(z*n,d)
        if j%2:l-=z;h-=y
        else:l+=y;h+=z
    l-=up(z*x*x*481,482*483*S*S)
    assert 0<=l<=h and h-l<S//10**30
    return lo-h,hi-l

F=Fraction
def lowroot(x):
    assert x>=0
    return F(isqrt((x*S*S)//1),S)
def highroot(x):return lowroot(x)+F(1,S)
def floor(x):return x*S//1
def ceil(x):return -floor(-x)

@lru_cache(None)
def Phi(x):
    t=max(-9*S,min(9*S,-ceil(x)))
    return F(gauss(t)[1],2*lo) if x<=9 else F(1)

def lower(x):return 1-Phi(-x)
def Exp(x):return F(exp(max(-100*S,ceil(x)))[1],S)
def exp_lo(x):return F(0) if x < -100 else F(exp(floor(x))[0],S)
def phi_lo(x):return exp_lo(-x*x/2)*S/(2*hi)
def phi_hi(x):return Exp(-x*x/2)*S/(2*lo)

eps=F(1,2**80)
R=Phi(-4)
size=2*R+eps
bad=eps/F('.002')
assert 4*bad<F('2e-21')
assert Phi(F('-.004')) < F('.499')*lower(F('3.996'))
assert 1-2*Phi(F('-.1'))>F('.079')
assert lower(F('3.55'))-F('.5') > F('.32')
assert lower(4)-Phi(F('.45'))>F('.32')
assert lowroot(1-size/lower(F('-3.55')))*F('.32')>F('.25')
assert Phi(F('-5.8'))<4*lower(-6)
assert F('5.8')+1/F('5.8')<6
assert lower(F('.25'))>F('.598')
assert 6*F('.099')<F('.598')
assert Phi(F('-1.7'))<F('.499')*F('.099')
assert Phi(F('-.8'))<F('.499')/2
assert 1-2*Phi(F('-.07'))>F('.055')
assert 4*Phi(-6)<lower(-5)<F('.5')
assert Phi(F('-4.30'))<2*lower(-4)
assert phi_hi(F(1))<F('.25') and 2*phi_hi(F(0))<F('.8')
assert phi_lo(F('.8'))>F('.28') and F('.004')*F('.28')>F('.001')
assert Phi(-2)*32<1

@lru_cache(None)
def base(t):
    v=lower(F(t,500))
    if v<=size:return F(0)
    return lowroot(1-size/v)

def bound(l,h):
    assert 0<=l<h<=F('.375')
    r,R1=lowroot(1-h*h),highroot(1-l*l)
    assert r>F('.926') and 4*r>9*h and F('4.5')*r>4
    assert 4*r-F('5.2')*h-F('.07')>0
    def intensity(x,d=0,cap=size):
        assert x>0 and 0<=d<=4 and cap>0
        last=size
        acc=old=F(0)
        for i in range(80,-1,-1):
            t=max(min(d,4),F(i,20))
            m=min(cap,size)
            arg=F(i+1,20)+F('.1')-4*r
            if i<80 and arg<0:
                m=min(m,(2*R*Phi(arg/h)+eps)/F('.079'))
            coef=4*Exp(-t*x-F(t)*t/2)
            assert coef>=old and 0<m<=last
            last=m
            acc+=(coef-old)*m
            old=coef
            if F(i,20)<=d:break
        return acc
    def Z(w):
        return (4-l*w)/R1 if w<=4*l else lowroot(16-w*w)
    def C(w):
        return Phi((w-4*l)/(R1 if w<4*l else lowroot(1-l*l)))
    def density(w):
        t=min(0,(w-4*l)/R1)
        return Exp((w*w-F(t)*t)/2)/r
    if l>=F('.325'):
        assert F('3.996')*l>F('.8')
        Lmin=(4-F('.8')*l-F('.004'))/R1
        assert phi_lo(F('.8'))>F('.28')
        assert (h*h+F('.004')**2)/(r*r)<F('.8')**2
    else:
        Lmin=F('3.85')
        z=Lmin*R1+F('.8')*h-4
        assert z<0 and Phi(z)+F('.125')*h*h/(r*r)<F('.499')
    c=F(-6)
    loss=F('.8')*h/r*4*Phi(c)/5
    def Ilo(t):return lower(t)/phi_hi(t)
    def Ihi(t):return Phi(t)/phi_lo(t)
    def hazard(t):return phi_lo(t)/Phi(-t)
    def hazder(t):return hazard(t)*(hazard(t)-t)
    assert hazder(F('-.1'))>F('.6') and hazder(F('-.3'))>F('.5')
    A=F('.003')+F('.38')*(h/r)**2
    assert Ihi(-A)*501 < 499*r*Ilo(r*A)
    assert (h/r)*A+F('.8')*(h/r)**2 < (F('.1') if h<=F('.275') else F('.3'))
    gain=F('19.2') if h<=F('.275') else F(16)
    assert r*F('4.5')>4
    m=F(0)
    for i in range(4500):
        a=-F(i,1000)
        loss0=Phi(4+r*a)-F('.5')
        if loss0>0:m=max(m,loss0/lower(a-F('.001')))
    y0=max(lower(4)-F('.5')-m*size, sum(phi_lo(F(4)-F(i,100))*base(-(5*(i+1)/r).__ceil__())/100 for i in range(399)))
    H=y0/phi_hi(F(0))-(h/r)**2/(4*phi_lo(F(0)))
    assert H>0
    def price(b):return Exp(-32-8*b-gain*l*l/(1-l*l))/((H-max(b,0))*phi_lo(F(4)))
    total=R+eps+loss
    # Each new cutoff caps the whole slope prefix at the preceding prices.
    lochoices=[(price(-A),F(0))]
    for m0 in range(0,181,5):
        b=F(m0,1000)
        if H-b<=F(1,8):continue
        assert 0<price(b)<lochoices[-1][0]
        best=total
        for k in range(25,55,3):
            d=4*r-F(k,10)*h-F('.07')
            short=(2*R*Phi(-F(k,10))+eps)/F('.055')
            if short>=best:continue
            for z in range(3,21):
                z0=-4/r-F(z,10)
                rat=(Ihi(b)-r*lower(d+z0)/phi_hi(F(0)))/(r*Ilo(-r*b))
                if 0<rat<1:
                    best=min(best,short+(Phi(z0)+eps+loss)/(1-rat))
        lochoices.append((price(b),best))
    levels=[F(499,1000)]+[F(k,100) for k in range(51,62)]
    shifts=list(map(lambda n:F(n,1000),[-4,24,49,74,99,124,149,174,200,225,251,277]))
    assert len(levels)==len(shifts) and lower(F('.29'))>levels[-1]
    Y=[F(0) for x in levels]
    for i in range(-400,-100):
        t=F(i,100)
        loc=r*(t+F('4.29'))-F('4.29')/r
        cost=F(0)
        for k in range(-70,70):
            q=F(k,20)
            prob=lower(q+F('.05'))-Phi(q)
            assert prob>0
            cost+=prob*base((loc+q*(l if k>=0 else h))*500//1)
        for k,x in enumerate(shifts):
            mass=lower(t+4+x+F('.01'))-Phi(t+4+x)
            assert mass>0
            Y[k]+=mass*max(0,cost-2*Phi((t+F('.01'))*r/h))
    prices=[]; caps=[]
    for i,x in enumerate(shifts):
        assert Phi(x)<levels[i]*lower(4+x),x
        assert Y[i]>0
        cp=Exp((16-(8+x)**2)/2)/Y[i]
        assert not prices or cp<prices[-1]
        prices.append(cp)
        boundcap=total
        if i+1<len(shifts):
            A1=levels[i+1]
            for k in range(430,681,2):
                t=F(k,100)
                v=lower((r*t-4)/h)
                if v<=A1:continue
                assert r*t>4 and 1>v>A1>F('.5')
                T=lower(Lmin-t)
                assert 0<T<1
                rat=(A1-v*T)/(1-A1-(1-v)*T)
                if 0<rat<1:
                    boundcap=min(boundcap,(Phi(-t)+eps)/(1-rat))
        caps.append(boundcap)
    # The price at the lower endpoint applies until the next slope.
    cprices=[p for p,_ in lochoices]
    ccaps=[cap for _,cap in lochoices[1:]]+[total]
    def excess(costs,masses,gamma):
        assert len(costs)==len(masses)
        penalties=[max(p-gamma,F(0)) for p in costs]+[F(0)]
        assert all(p>=q for p,q in zip(penalties,penalties[1:]))
        return sum((p-q)*mass for p,q,mass in zip(penalties,penalties[1:],masses))
    first=min(gamma*total+excess(prices,caps,gamma)+excess(cprices,ccaps,gamma)
              for gamma in [F(0),*prices,*cprices])
    limit=(eps+loss)/F('.002')
    tiny=C(c)*intensity(Z(c),cap=limit)/lower(c)
    mid=F(0)
    for i in range(int(4*c),1):
        w=F(i,4)
        v=w+F('.25')
        p=lower(w)/8
        d=max([F(0)]+[a/R1 for a in map(F,['.5','1','1.5','2'])
                        if Phi(a-4)<F('.499')*p])
        if p<=Phi(c):d=F(0)
        u=intensity(Z(v))
        big=intensity(Z(v),d)+4*bad
        mid+=density(v)*(big*u/p+(Phi(v)-lower(w))*(u/p)**8/factorial(8))
    top=F(0)
    for i in range(1,8):
        w=F(i,4)
        v=w+F('.25')
        u=intensity(Z(v))
        big=intensity(Z(v),F('2.3')/R1)+4*bad
        top+=C(v)*(u*big/(F('.099')*(lower(w)-F('.5')))+(u/F('.099'))**6/factorial(6))
    # Residual above a large retention.
    extra=F(0)
    for i in range(36):
        w=F(i,4)
        v=w+F('.25')
        x=(4-h*v)/R1
        extra+=2*Exp(F(v*v,2)-max(F(0),v-4*h)**2/2)/r*Phi(-w)*intensity(x)*intensity(x,F('3.2')/R1)
    extra+=8*size*Phi((4*h-9)/R1)
    assert Phi(-2)*32<1
    rest=Phi(-9)+(8*size)**5/factorial(5)+12*bad
    return first,tiny,mid,top,extra,rest

if __name__=='__main__':
    mesh=[F(i,40) for i in range(14)]+[F(k,200) for k in range(70,76)]
    assert mesh[0]==0 and mesh[-1]==F('.375')
    maximum=0
    for l,h in zip(mesh,mesh[1:]):
        pieces=bound(l,h)
        full=sum(pieces)
        print(int(1000*l),int(1000*h),*(up(v.numerator*10**21,v.denominator) for v in (*pieces,full)),flush=True)
        maximum=max(maximum,full)
        assert full<F('1.8e-15')
    print('maximum',up(maximum.numerator*10**21,maximum.denominator))
