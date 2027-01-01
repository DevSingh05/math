"""Independent lists for 0 < s <= .325."""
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
assert phi_hi(F(1))<F(".25") and lower(F("-5"))>4*Phi(-6)
assert 6*F('.099')<F('.598')
assert Phi(F('-1.7'))<F('.499')*F('.099')
assert F('3.46')**2<12

assert Phi(F('-.8'))<F('.499')/2
assert lowroot(F(1)-F('.325')**2)>F('.945')
assert 2*Phi(-F('.945')/F('.325'))<F('.004')
assert Phi(F('.12'))<F('.55')*lower(F('4.12')) and lower(F('.13'))>F('.55')
assert Phi((4-F('4.9')*F('.945'))/F('.325'))<F('.027')
assert phi_lo(F('.1'))>F('.39') and phi_hi(F(0))<F('.4')
cap=lower(F('-1.05'))
qmax=(F('.55')-F('.973')*cap)/(F('.45')-F('.027')*cap)
assert qmax<1
poor=(Phi(F('-4.9'))+eps)/(1-qmax)
assert poor<R/5

assert 4*lowroot(F('.89'))>9*F('.325')

@lru_cache(None)
def base(t):
    v=lower(F(t,500))
    if v<=size:return F(0)
    return lowroot(1-size/v)

def bound(j):
    l,h=F(j,40),F(j+1,40)
    r,R1=lowroot(1-h*h),highroot(1-l*l)
    def intensity(x,d=0,cap=size):
        acc=old=F(0)
        for i in range(80,-1,-1):
            t=max(min(d,4),F(i,20))
            m=min(cap,size)
            arg=F(i+1,20)+F('.1')-4*r
            if i<80 and arg<0:
                m=min(m,(2*R*Phi(arg/h)+eps)/F('.079'))
            coef=4*Exp(-t*x-F(t)*t/2)
            assert coef>=old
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
    y=F(0)
    for i in range(399):
        t=-F(i,100)
        v=lower((t-F('.01'))/r)
        if v>size:
            y+=phi_lo(t+F('3.996'))*lowroot(1-size/v)/100
    # Global loss on the nonpositive scores.
    m=0
    for i in range(4300):
        x=-F(i,1000)
        loss=Phi(F('3.996')+r*x)-lower(F('-.004'))
        if loss>0:
            m=max(m,loss/lower(x-F('.001')))
    y=max(y,lower(F('3.996'))-Phi(F('-.004'))-m*size)
    assert F('4.3')*r>4
    # A length shorter than 3.85 is incompatible with goodness.
    z=(F('3.85')*R1+F('.8')*h-4)
    assert z<0 and Phi(z)+F('.125')*h*h/(r*r)<F('.499')
    high=rich=F(0)
    for i in range(-400,-100):
        t=F(i,100)
        mass=lower(t+F('4.006'))-Phi(t+F('3.996'))
        loc=r*(t+F('4.13'))-F('4.13')/r
        cost=F(0)
        for k in range(-70,70):
            q=F(k,20)
            prob=lower(q+F('.05'))-Phi(q)
            cost+=prob*base((loc+q*(l if k>=0 else h))*500//1)
        high+=mass*max(0,cost-F('.004'))
        rich+=(lower(t+F('4.13'))-Phi(t+F('4.12')))*max(0,cost-F('.004'))
    term=Exp((16-F('7.996')**2)/2)
    p1=max(term*Exp(-4*l*l/(1-l*l))/y, Exp((16-F('8.12')**2)/2)/rich)
    p2=term/high
    c=F(-6)
    loss=F('.8')*h/r*4*Phi(c)/5
    first=(R+eps+loss)*p1+max(0,p2-p1)*poor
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
        extra+=2*Exp(8)/r*Phi(-w)*intensity(x)*intensity(x,F('3.2')/R1)
    extra+=8*size*Phi((4*h-9)/R1)
    assert Phi(-2)*32<1
    rest=Phi(-9)+(8*size)**5/factorial(5)+12*bad
    return first,tiny,mid,top,extra,rest

if __name__=='__main__':
    for j in range(13):
        pieces=bound(j)
        full=sum(pieces)
        print(j,*(up(v.numerator*10**21,v.denominator) for v in (*pieces,full)),flush=True)
        assert full<F('3e-15')
