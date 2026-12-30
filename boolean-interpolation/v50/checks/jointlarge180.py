"""Exact arithmetic for the unrestricted-list estimate at s >= .375. Run with python3 -IB."""
from functools import lru_cache
from fractions import Fraction as F
from math import factorial, isqrt, prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

S = 10**60
eps = F(1,2**80)
def floor(x): return x.numerator // x.denominator
def ceil(x): return -floor(-x)
def up(a,b): return -((-a)//b)
def atan(q):
    l=sum(F((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(60))
    return l,l+F(1,121*q**121)
a,b=atan(5)
c,d=atan(239)
lo=isqrt(floor((8*a-2*d)*S*S))
hi=isqrt(floor((8*b-2*c)*S*S))+1
assert hi-lo<=2

@lru_cache(None)
def expbounds(x):
    assert abs(x)<=100*S
    l=h=y=z=S
    for i in range(1,49):
        y=y*abs(x)//(256*i*S)
        z=up(z*abs(x),256*i*S)
        l+=y
        h+=z
    h+=2*up(z*abs(x),256*49*S)
    for i in range(8):
        l=l*l//S
        h=up(h*h,S)
    return (S*S//h,up(S*S,l)) if x<0 else (l,h)
def E(x): return F(expbounds(ceil(x*S))[1],S)
def e(x): return F(expbounds(floor(x*S))[0],S)
def phi(x): return E(-F(x*x,2))*S/(2*lo)
def philo(x): return e(-F(x*x,2))*S/(2*hi)
@lru_cache(None)
def normal(t):
    if t<0:
        a,b=normal(-t)
        return S-b,S-a
    if t>10*S:
        return 0,normal(10*S)[1]
    l=h=y=z=t
    for i in range(1,241):
        num=t*t*(2*i-1)
        den=2*i*(2*i+1)*S*S
        y=y*num//den
        z=up(z*num,den)
        if i%2:
            l-=z
            h-=y
        else:
            l+=y
            h+=z
    l-=up(z*t*t*481,482*483*S*S)
    assert 0<=l<=h<lo and h-l<S//10**30
    return (lo-h)*S//(2*hi),up((hi-l)*S,2*lo)
def Q(x): return F(normal(floor(x*S))[1],S)
def q(x): return F(normal(ceil(x*S))[0],S)

def root(s): return F(isqrt(floor(S*S*(1-s*s))),S)
def above(s): return root(s)+F(1,S)
R=Q(4)
D=2*R+eps
A0=eps/F('.002')
def units(x): return ceil(x*10**21)
def sqrtdown(x): return F(isqrt(floor(x*S*S)),S)
assert phi(0)<F('.4') and phi(1)<F('.25') and philo(F('.2'))>F('.38')
assert 1-2*Q(F('.1'))>F('.079')
assert q(-F('3.55'))-F('.5')>F('.32') and q(-4)-Q(-F('.45'))>F('.32')
assert sqrtdown(1-D/q(F('3.55')))*F('.32')>F('.25')
assert Q(F('.004'))<F('.499')*q(-F('3.996'))
assert 2*Q(F('.68'))<F('.499')
a=F('3.32')
assert (4*a-a*a/2+8)*S*S>10*hi*hi
assert q(-F('.25'))>F('.598') and F('.598')>6*F('.099')
assert Q(F('1.7'))<F('.499')*F('.099')
assert F('3.46')**2<12

def small(j):
    l,h=F(j,40),F(j+1,40)
    r,R1=root(h),above(l)
    def intensity(x,d=0):
        assert x>0 and d>=0
        last=D
        acc=old=F(0)
        for i in range(80,-1,-1):
            t=max(min(d,4),F(i,20))
            m=D
            arg=F(i+1,20)+F('.1')-4*r
            if i<80 and arg<0:
                m=min(m,(2*R*Q(-arg/h)+eps)/F('.079'))
            coef=4*E(-t*x-F(t)*t/2)
            assert coef>=old and 0<m<=last
            last=m
            acc+=(coef-old)*m
            old=coef
            if F(i,20)<=d:break
        return acc
    def Z(w):
        return (4-l*w)/R1 if w<=4*l else sqrtdown(16-w*w)
    def C(w):
        return Q((4*l-w)/(R1 if w<4*l else root(l)))
    def density(w):
        t=min(0,(w-4*l)/R1)
        return E((w*w-F(t)*t)/2)/r
    y=F(0)
    for i in range(399):
        t=-F(i,100)
        v=q((F('.01')-t)/r)
        if v>D:
            y+=philo(t+F('3.996'))*sqrtdown(1-D/v)/100
    c=-F(5 if j<18 else '3.5' if j<24 else '3.25')
    first=(R+eps)*E((16-F('7.996')**2)/2-10*l*l/(1-l*l))/y
    tiny=C(c)*intensity(Z(c))/q(-c)
    mid=F(0)
    for i in range(int(4*c),1):
        w=F(i,4)
        v=w+F('.25')
        p=q(-w)/8
        d=max([F(0)]+[a/R1 for a in map(F,['.5','1','1.5','2'])
                        if Q(4-a)<F('.499')*p])
        if p<=Q(-c):d=F(0)
        u=intensity(Z(v))
        big=intensity(Z(v),d)+4*A0
        mid+=density(v)*(big*u/p+(Q(-v)-q(-w))*(u/p)**8/factorial(8))
    top=F(0)
    for i in range(1,8):
        w=F(i,4)
        v=w+F('.25')
        u=intensity(Z(v))
        big=intensity(Z(v),F('2.3')/R1)+4*A0
        top+=C(v)*(u*big/(F('.099')*(q(-w)-F('.5')))+(u/F('.099'))**6/factorial(6))
    return first+tiny+mid+top+4*A0

def exceptional():
    u=4*D
    t1=2*u*Q(F('3.35')/above(F('.9')))
    assert F('.099')*(q(-F('.25'))-F('.5'))>F('.0097')
    assert F('2.3')/above(F('.9'))>4
    b=u*E(-4*F('3.46')-8)+4*A0
    t2=Q(F('1.6')/above(F('.9')))*(u*b/F('.0097')+(u/F('.099'))**6/factorial(6))
    return t1+t2

def tails():
    assert Q(2)*2**5<1 and Q(4)*2**14<1
    assert Q(F('5.5'))*2**25<1
    assert 1-E(-F('.049'))>D/q(3)
    def prefix(g,b,u):
        return 2*Q(F(g))+F('.8')*F(b)/3+eps/q(9)+E(-F(u))<1
    assert 3*58**2>10000 and 7*114**2>90000
    assert prefix('2.5','.58','.19') and prefix('1','1.14','.98')
    return ((8*D)**5/factorial(5)+F('.098')**14/factorial(14)
            +3*Q(9)+Q(3)*(F('.38')**14/factorial(14)+F('1.96')**25/factorial(25)))

# a=Phi(u), ql < -Phi^(-1)(a/2) < qh, mh >= phi(u)/a, V upper variance.
def row(u):
    l,h=0,7000
    while h-l>1:
        m=(l+h)//2
        if 2*q(F(m,10000))>Q(-u): l=m
        else:h=m
    ql,qh=F(l,10000),F(h,10000)
    assert 2*q(ql)>Q(-u) and 2*Q(qh)<q(-u)
    assert 2*Q(qh+F('.001'))<F('.9995')*q(-u)
    ml,mh=philo(u)/Q(-u),phi(u)/q(-u)
    return u,ql,qh,mh,1-u*ml-ml**2

J=F('.5')
step=F('.125')
off=F('.01')
rows=[row(i*step) for i in range(21)]
assert rows[0][2]<=F('.6745')
assert 1-Q(step+off)/q(step)>F('.008')
assert 1-Q(3)/q(F('2.5'))>F('.78')
assert 2**2+3**2<16 and F('2.5')*root(F('.76'))>2*F('.76')

def cut(s,t,data,lo,hi,T=None):
    u,ql,qh,mh,V=data
    a=q(-u)
    R1=above(s)
    r=root(t)
    ell=4-qh-F('.001')
    if t<=F('.55'):
        tau=F('.34')*(t/r)**2*V+F('.001')
        assert 0<tau<F('.2')
        ell=max(ell,4-t*mh-R1*tau)
    bad=2*eps/(F('.0005')*a)
    h=(4-s*qh)/R1
    H=(4-t*ql)/r
    assert 4*s>qh and (h-J+4*r)/t>F('8.6')
    def c(y):return 1-2*Q(ql+y*r/t)/a
    M=F('.8')*R1/(s*a)
    k=h+1/M
    B=M*(phi(h)-h*q(h)-philo(k)+k*Q(k))+eps if k<=10 else M*(phi(h)-h*q(h))+eps
    assert c(F('.02'))>0 and h>J
    strip=sum(c(y)*e(h*y-y*y/2)/50 for y in (F(j,50) for j in range(1,25)))
    x=B/(philo(H)*strip)
    assert 0<x<1 and c(J)>0
    K=1+x/(2*(1-x))
    if T is None:
        # Positive selector bands. Freeze c at 1.5.
        assert (4-t*(hi or lo))/R1>2
        den=prev=0
        for i in range(21):
            y=J+F(i,20)
            now=c(y)
            assert now>prev
            den+=(now-prev)*(q(y+ell/r-h)-Q(2+ell/R1))
            prev=now
        upper=1
        if hi is not None:
            num=s*(4+ell)-hi
            upper=Q(num/(R1 if num>0 else r))
        num=t*(4+ell)-lo
        part=upper-q(num/(r if num>0 else R1))
    else:
        # T=-1 restricts z from above. T=2 uses the full positive w range.
        den=c(J)*(q(J+ell/r-h)-Q(T+ell/R1))
        part=1
        if T==-1:
            num=4*r-t*t*ell/r-T
            part=Q(num/(t if num>0 else s))
    assert part>0 and den>0
    return bad+B*K*E(-4*ell-ell*ell/2)*part/(a*den)

def high(s,t):
    if s>=F('.76'):
        return cut(s,t,rows[0],0,None,2)+Q(F('8.6'))
    total=F(0)
    for i,data in enumerate(rows):
        lo=i*step+off if i else F(0)
        hi=(i+1)*step+off if i<20 else None
        total+=cut(s,t,data,lo,hi)
    # X(2) <= 4(N_{1.5} + D exp(-3-1.5^2/2)).
    N=(2*R*Q((4*root(t)-F('1.6'))/t)+eps)/F('.079')
    x2=min(D/q(-2),4*(N+D*E(-F('4.125'))))
    ratio=max(D/q(1)/F('.78'),x2/F('.008'))
    total+=cut(s,t,rows[0],0,None,-1)+ratio*cut(s,t,rows[0],0,None,2)
    return total+Q(F('8.6'))

assert above(F('.93'))<F('.368')
assert F('9.1')*above(F('.93')) < 4-F('.6745')*F('.93')
assert 2*Q((4-F('8.75')*F('.368')))<F('.88')/2
extreme=4*(Q(F('8.75'))+(Q(F('9.1'))+eps)/F('.12'))

if __name__=='__main__':
    rest=tails()
    print('Ceilings in units of 10^-21')
    print('tail',units(rest),'low at .90 and above',units(exceptional()+rest))
    print('s times 1000, low, high, sum')
    maximum=0
    for j in range(15,38):
        low=(small(j) if j<36 else exceptional())+rest
        start=25*j
        width=5
        vals=[]
        for i in range(start,start+25,width):
            s,t=F(i,1000),F(i+width,1000)
            vals.append(high(s,t) if i<930 else extreme)
        H=max(vals)
        print(start,units(low),units(H),units(low+H),flush=True)
        maximum=max(maximum,low+H)
    assert exceptional()+rest+extreme<=maximum
    print('maximum',units(maximum))
    assert maximum<F('1.8e-15')
