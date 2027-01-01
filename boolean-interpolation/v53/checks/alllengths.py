"""Uniform derivative estimate for independent lists, with assertions."""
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
bad=eps/F('.004')
assert 4*bad<F('1e-21')
assert Phi(F('-.01')) < F('.498')*lower(F('3.99'))
assert 1-2*Phi(F('-.1'))>F('.079')
assert lower(F('3.55'))-F('.5') > F('.32')
assert lower(4)-Phi(F('.45'))>F('.32')
assert lowroot(1-size/lower(F('-3.55')))*F('.32')>F('.25')
assert Phi(F('-5.8'))<4*lower(-6)
assert F('5.8')+1/F('5.8')<6
assert lower(F('.25'))>F('.598')
assert 6*F('.099')<F('.598')
assert Phi(F('-1.7'))<F('.498')*F('.099')
assert F('3.46')**2<12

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
            y+=phi_lo(t+F('3.99'))*lowroot(1-size/v)/100
    c=-F(6 if j<8 else 5 if j<18 else '3.5' if j<24 else '3.25')
    loss=F('.8')*h/r*4*Phi(c)/5 if j<8 else F(0)
    first=(R+eps+loss)*Exp((16-F('7.99')**2)/2-4*l*l/(1-l*l))/y
    limit=(eps+loss)/F('.004') if j<8 else size
    tiny=C(c)*intensity(Z(c),cap=limit)/lower(c)

    mid=F(0)
    for i in range(int(4*c),1):
        w=F(i,4)
        v=w+F('.25')
        p=lower(w)/8
        d=max([F(0)]+[a/R1 for a in map(F,['.5','1','1.5','2'])
                        if Phi(a-4)<F('.498')*p])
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
    return first,tiny,mid,top

def exceptional():
    q=4*size
    t1=2*q*Phi(F('-3.35')/highroot(F('.19')))
    assert F('2.3')/highroot(F('.19'))>4
    b=q*Exp(-4*F('3.46')-8)+4*bad
    t2=Phi(-F('1.6')/highroot(F('.19')))*(q*b/F('.0097')+(q/F('.099'))**6/factorial(6))
    return t1+t2

def tails():
    assert Phi(-2)*2**5<1 and Phi(-4)*2**14<1
    assert Phi(F('-5.5'))*2**25<1
    assert 1-Exp(F('-.049'))>size/lower(-3)
    def prefix(g,q,u):
        return 2*Phi(-F(g))+F('.8')*F(q)/3+eps/lower(-9)+Exp(-F(u))<1
    assert 3*58**2>10000 and 7*114**2>90000
    assert prefix('2.5','.58','.19') and prefix('1','1.14','.98')
    return ((8*size)**5/factorial(5)+F('.098')**14/factorial(14)
            +3*Phi(-9)+Phi(-3)*(F('.38')**14/factorial(14)+F('1.96')**25/factorial(25)))

if __name__=='__main__':
    rest=tails()
    print('Tail bound in units of 10^-21',up(rest.numerator*10**21,rest.denominator))
    assert lower(F('-5'))>4*Phi(-6)
    assert exceptional()+rest<F('1e-17')
    mx=0
    for j in range(36):
        parts=bound(j)
        full=sum(parts)+rest+4*bad
        print(j,*(up(q.numerator*10**21,q.denominator) for q in (*parts,full)),flush=True)
        mx=max(mx,full)
    assert mx<F('3.6e-15')
