"""Finite rational certificate for the independently thinned lists."""
from math import isqrt
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Use assertions for verification.")
S = 10**60
H = 4000
M=[30418515,195867776,161367058,329118490,252734303,
   420396089,318218588,486562490,366190552,536178946,
   402002573,574300169,429039239,604034304,449473023,
   627363324,464740550,645603844,475830325,355559820]
lists = [(S*(374+4*i)//100, S*m//10**11) for i,m in enumerate(M)]
assert len(lists)==20 and sum(M)*64*100<=520*10**11
assert S%H==0 and S%(2*H**2)==0 and S%(100*H)==0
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
    e,f=expbox(-mu)
    if z==0:return e-S,f-S
    if z==S:return S-f,S-e
    assert 0<z<S
    y=64*mu
    limit=up(4*y,S)+50
    assert 0<limit<len(xi_lo)
    if z+xi_lo[limit]>=S:
        # At Z~Poisson(y/S), Pr(Z>limit) <= exp((e−1)y/S−limit).
        return S-f-2*S//10**20,S-e
    assert 0<=y<=200*S
    p,q=expbox(-y)
    b=t=S
    lo=hi=z
    for j in range(1,len(xi_lo)):
        if z+xi_hi[j]<=S:break
        b=b*y//(j*S)
        t=up(t*y,j*S)
        lo+=b*max(0,z-S+xi_lo[j])//S
        hi+=up(t*(z-S+xi_hi[j]),S)
    else:raise ArithmeticError()
    return 2*z-S+e-2*up(hi*q,S),2*z-S+f-2*(lo*p//S)

xi_lo,xi_hi=[S],[S]
for _ in range(4096):
    xi_lo.append(63*xi_lo[-1]//64)
    xi_hi.append(up(63*xi_hi[-1],64))

def check_integrals():
    a,b=[0]*len(lists),[0]*len(lists)
    for i in range(-7*H,7*H+1):
        x=i*S//H
        g1,g2=expbox(4*x-x*x//(2*S))
        z=-24*S//100-2491*x//300
        z=(S if z>=8*S else cdf(z))
        l=h=0
        wt=1 if abs(i)==7*H else 2
        y1,y2=expbox(-374*x//100)
        d1,d2=expbox(-4*x//100)
        for j,(length,m) in enumerate(lists):
            l+=m*y1//S
            h+=up(m*y2,S)
            v1,v2=value(z,l)
            v1-=h-l+3*S//10**14
            v2+=h-l+3*S//10**14
            a[j]+=wt*min(v1*g1,v1*g2)
            b[j]+=wt*max(v2*g1,v2*g2)
            y1,y2=y1*d1//S,up(y2*d2,S)
    last=0
    gaps=[]
    for j,(_,m) in enumerate(lists):
        lower=(a[j]-last)*10**6//(2*H*S*m)
        assert lower>420,(j,lower)
        last=b[j]
        gaps.append(lower)
    print("Least scaled trapezoid surplus in millionths",min(gaps))
    assert F(40000,8*H**2)+F(1,10**6)<F(min(gaps),10**6)


crossings=[0,0,195,173,157,143,132,122,113,105,98,91,84,79,73,68,62]

def check_subtrees():
    G=500
    assert S%(2*G**2)==0
    out=[[0]*17 for _ in lists]
    def prefix(x):
        u=v=0
        ans=[]
        for L,m in lists:
            low,high=expbox(-L*x//S)
            u+=64*m*low//S
            v+=up(64*m*high,S)
            ans.append((u,v))
        return ans
    left=prefix(-8*S//10)
    for i in range(-8*G//10,4*G):
        a,b=i*S//G,(i+1)*S//G
        right=prefix(b)
        for idx,(L,m) in enumerate(lists):
            x,y=right[idx][0],left[idx][1]
            lo=hi=0
            for j in range(16,1,-1):
                den=64*S*j
                edge=crossings[j]*(S//1000)
                lo=(S if b<=edge else -S)+63*min(x*lo,y*lo)//den
                hi=(S if a<edge else -S)+up(63*max(x*hi,y*hi),den)
                A=(j-1)*(374*S//100)+L-4*S
                low=expbox((-A*b-b*b//2)//S-y)[0]
                high=expbox((-A*a-a*a//2)//S-x)[1]
                out[idx][j]+=min(lo*low,lo*high)//S
        left=right
    # Beyond 4 the polynomial in raw mass is at most 2 in absolute value.
    assert up(520*expbox(-374*4*S//100)[1],100)<S
    assert 2*expbox(-348*4*S//100)[1]*10**6<3*S
    result=min(min(y[2:]) for y in out)//G
    assert result>5*S//1000
    print("Least budget integral before tail deduction, in millionths",result*10**6//S)


W=F(63,64)
s,r=F(300,2509),F(2491,2509)
assert s*s+r*r==1
def lower(x):return F(expbox((S*x)//1)[0],S)
def upper(x):return F(expbox(-((-S*x)//1))[1],S)
def tailupper(x):
    if x>=-6:return F(cdf(-((-S*x)//1)),S)+F(1,10**14)
    return F(2,5)*upper(-x*x/2)/(-x)
def cap(y):return F(520,100)*upper(-F(450 if y<0 else 374,100)*y)
groups=[(24,29),(40,-20),(60,-64),(100,-128),(180,-220),(300,-320),
        (500,-440),(800,-580),(1200,-720),(2000,-950),(2600,-1090),
        (3400,-1250),(3600,-1290),(None,-1330)]
def check_large():
    assert W**3601<F(1,2**81)
    def rate(t):
        return tailupper((4*(1-r)+r*t)/s)
    for j in range(2,17):
        assert rate(F(crossings[j],1000))<W**j
    n=17
    gaps=[]
    for end,u in groups:
        t=F(u,1000)
        val=W**end if end else W**3600/100
        assert rate(t)<val,(n,float(rate(t)/val))
        A=F(374,100)*n-4
        z=cap(t)
        slope=A+t-F(9,2)*z
        assert slope>0,(n,float(slope))
        def interval(i):
            a,b=F(i,200),F(i+1,200)
            ex=(A+t)*a-b*b/2-z*(upper(F(9,2)*b)-1)
            return lower(min(ex,4))
        gap=slope*sum(interval(i) for i in range(130))/200
        assert gap>400
        gaps.append(gap)
        if end:n=end+1
    print('Least large-count ratio, lower in hundredths',int(min(gaps)*100))
def check_eta():
    x=F(-215387469407,100000000000)
    assert tailupper(x)<F(1,64)
    def expo(z):return -4*(1+r)*z+s*s*z*z/2
    ls=[(F(l,S),F(m,S))for l,m in lists]
    linear=sum(64*m*lower(expo(l))*F(cdf(((x-4*s)/r-l*s)*S//1),S) for l,m in ls)
    quad=sum(2048*m*n*upper(expo(l+k))for l,m in ls for k,n in ls)
    print('Opposite layer fraction, lower in units of 10^-23',int((linear-quad)*10**23))
    assert linear-quad>F('5.624084e-17')


def variation():
    # Active intervals of the signed-price derivatives.
    assert 2*9*64*F(2,5)<660*W**20
    assert upper(F(1,2))/2<F(825,1000)
    for j,k,t in ((21,100,-130),(101,300,-320),(301,1024,-660)):
        z=F(t,1000)
        assert cap(z)<=F(j,2)
        assert tailupper((4*(1-r)+r*z)/s)<W**(k+1)

    def geometric(x,j):
        # Sum over k>=j of x^k [4(2+10(2k+1))+4608(1.5+k/63)].
        A=48+4608*F(3,2)
        B=80+F(4608,63)
        return x**j*((A+B*j)/(1-x)+B*x/(1-x)**2)
    small=sum((48+80*j+4*660)*F(1000000,isqrt((j+1)*10**12)) for j in range(21))
    total=10+8*20+5*1300+small+geometric(F(825,1000),21)+geometric(W,1025)
    assert total<40000
    print("Total variation less than",int(total)+1)

def check_cost():
    from pathlib import Path
    from runpy import run_path
    from contextlib import redirect_stdout
    from io import StringIO
    with redirect_stdout(StringIO()):
        env=run_path(str(Path(__file__).with_name('prices.py')))
    p,Box=env['p'],env['Box']
    eta=Box('5.624084e-17')
    q=p-(p-Box(1)/2**82)/(32*(1-eta))
    previous=p-(p-Box(1)/2**82)/(32*(1-Box('5.433090476e-17')))
    assert q<Box('.238263763743146560368776')
    assert previous-q>Box('1.4679e-20')
    assert q-Box('.23826376374314652415137625184414661')<Box('3.622e-17')
    print("Upper expression",q.fmt(43))
    print("Gain vs edition 32", (previous-q).fmt(43))
    print("Gap from the lower estimate",(q-Box('.23826376374314652415137625184414661')).fmt(43))

if __name__=='__main__':
    check_cost()
    variation()
    check_large()
    check_eta()
    check_subtrees()
    check_integrals()
