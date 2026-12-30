"""Finite rational certificate for the independently thinned lists."""
from math import isqrt
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Use assertions for verification.")
S = 10**60
H = 1000
M = [284752,5524259,5164924,11429098,9938183,16657751,14354038,
     21333512,18347775,25491285,21912726,29168289,25066664,32404884,
     27837735,35241821,30257937,37718394,32359778,39871457,34174615,
     41734966,35731852,43339875,37058570]
lists = [(S*(398+4*i)//100,S*m//10**10) for i,m in enumerate(M)]
assert len(lists)==25 and sum(M)<=640000000
assert all(398*S<=100*l<=500*S for l,m in lists)

def up(a,b):
    return -((-a)//b)

def expbox(x):
    # Return enclosing integers in units 1/S.
    if x<=-200*S:
        return 0,1
    assert x<=200*S
    a,den = abs(x),256*S
    lo=hi=b=t=S
    for j in range(1,47):
        b=b*a//(den*j)
        t=up(t*a,den*j)
        lo+=b
        hi+=t
    hi+=2*up(t*a,den*47)
    if x<0:
        lo,hi=S*S//hi,up(S*S,lo)
    for _ in range(8):
        lo,hi=lo*lo//S,up(hi*hi,S)
    return lo,hi

def atan(x):
    # 60 alternating terms, add the next for the upper end.
    z=sum(F((-1)**j,x**(2*j+1)*(2*j+1)) for j in range(60))
    return z,z+F(1,121*x**121)

u,v=atan(5)
w,y=atan(239)
pi1,pi2=16*u-4*y,16*v-4*w
c1=isqrt(int(S*S/(2*pi2)))
c2=isqrt(int(S*S/(2*pi1)))+1
assert c2-c1<=3

def cdf(x):
    # Return a lower bound in units 1/S with error at most 10^-14.
    if x<=-8*S:
        return 0
    if x>=8*S:
        return S-S//10**14
    a=abs(x)
    lo=hi=b=t=a
    for j in range(1,201):
        num,den=a*a*(2*j-1),2*S*S*j*(2*j+1)
        b=b*num//den
        t=up(t*num,den)
        if j%2:
            lo-=t
            hi-=b
        else:
            lo+=b
            hi+=t
    lo-=up(t*a*a*401,2*S*S*201*403)
    assert lo>=0
    il,ih=lo*c1//S,up(hi*c2,S)
    assert ih-il<S//10**24
    return (S//2+il) if x>=0 else (S//2-ih)

def value(z,mu):
    # Lower and upper bounds at the chosen rate z, intensity mu.
    e,f=expbox(-mu)
    if z==0:
        return e-S,f-S
    if z==S:
        return S-f,S-e
    assert 0<z<S and 0<=mu<=S
    lo=hi=z
    b=t=S
    j=1
    while True:
        assert j<60
        v=z-S+(S>>j)
        if v<=0:
            break
        b=b*2*mu//(j*S)
        t=up(t*2*mu,j*S)
        lo+=v*b//S
        hi+=up(v*t,S)
        j+=1
    return (2*z-S+e-2*up(hi*f*f,S*S),
            2*z-S+f-2*(lo*e*e//(S*S)))

def check_integrals():
    a,b=[0]*len(lists),[0]*len(lists)
    for i in range(-7*H,7*H+1):
        x=i*S//H
        g1,g2=expbox(4*x-x*x//(2*S))
        z=-8*S//100-2499*x//100
        z=(S if z>=8*S else cdf(z))
        l=h=0
        wt=1 if abs(i)==7*H else 2
        for j,(length,m) in enumerate(lists):
            y1,y2=expbox(-length*x//S)
            l+=m*y1//S
            h+=up(m*y2,S)
            v1,v2=value(z,l)
            v1-=h-l+2*S//10**14
            v2+=h-l+2*S//10**14
            a[j]+=wt*min(v1*g1,v1*g2)
            b[j]+=wt*max(v2*g1,v2*g2)
    last=0
    gaps=[]
    for j,(_,m) in enumerate(lists):
        lower=(a[j]-last)*10**6//(2*H*S*m)
        assert lower>1500,(j,lower)
        last=b[j]
        gaps.append(lower)
    print("Least scaled trapezoid surplus in millionths",min(gaps))
    assert F(500,H*H)+F(1,10**6)<F(1500,10**6)

def check_multiple():
    for d,A in [(15,396),(50,3182)]:
        # d and A are scaled by 100, and x is measured from -d/100.
        z=8*S//100-2499*d*S//10000
        if d==15:
            assert cdf(z)+S//10**14 < S//256
        else:
            # At 12 standard deviations use Markov on the exponential.
            assert z<=-12*S and 100*(2**80)*expbox(-72*S)[1]<S
        total=0
        for k in range(1,51):
            X=(d+k)*S//100
            v=expbox(5*X)[1]
            ex=A*(k-1)*S//10000-X*X//(2*S)-up(128*v,1000)
            total+=A*expbox(ex)[0]
        assert total>14000*S
        print("Multiple-hit integral at",d,"hundredths, lower bound in hundredths",total//(100*S))

def check_opposite():
    s,r=F(100,2501),F(2499,2501)
    assert r*r+s*s==1
    def exponent(y):
        return -4*y*(1+r)+s*s*y*y/2
    lower,upper=0,0
    for l,m in lists:
        L=F(l,S)
        arg=(-4*s/r-L*s)*S
        lower+=2*m*expbox(exponent(L)*S//1)[0]*cdf(arg//1)
        for j,b in lists:
            upper+=2*m*b*expbox(-((-exponent(L+F(j,S))*S)//1))[1]
    eta=F(lower-upper,S**3)
    assert eta>F('3.277e-17')
    print("Opposite fraction, lower bound in units of 10^-23",int(eta*10**23))

def check_cost():
    from pathlib import Path
    from runpy import run_path
    from contextlib import redirect_stdout
    from io import StringIO
    with redirect_stdout(StringIO()):
        env=run_path(str(Path(__file__).with_name('prices.py')))
    p,Box=env['p'],env['Box']
    eta=Box('3.277e-17')
    q=p-(p-Box(1)/2**82)/(32*(1-eta))
    previous_floor=p-p*Box(expbox(30305*S//10**21)[1]*F(1,S))/32
    print("Upper expression",q.fmt(42))
    print("Gain vs finite lists, lower bound", (previous_floor-q).fmt(42))
    print("Gap from the lower estimate",(q-Box('.23826376374314652415137625184414661')).fmt(42))
    assert previous_floor-q>Box('1.89e-20')
    assert q<Box('.238263763743146560549171')

if __name__=='__main__':
    check_multiple()
    check_opposite()
    check_cost()
    check_integrals()
