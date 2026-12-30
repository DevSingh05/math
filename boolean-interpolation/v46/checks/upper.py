"""Finite rational certificate for the independently thinned lists."""
from math import isqrt
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Use assertions for verification.")
S = 10**60
H = 3200
M=[17692089, 66180944, 60266375, 108569741, 92929720, 141518473, 119548082, 168326020, 141579627, 190559864, 160015702, 209257245, 175594687, 225163817, 188876032, 238831877, 200286149, 250676512, 210152149, 261012554, 218726038, 270082354, 226203560, 278073310, 232738733, 285132169, 238453507, 291375756, 243445038, 296897888, 247792720, 301774501, 251561403, 306068420, 254805445, 309832215, 257570385, 313110319, 259895792, 315940967, 261815492, 318357869, 263359623, 252171044]
lists=[(S*(372+2*i)//100,S*m//10**11) for i,m in enumerate(M)]
assert all(m>0 for m in M) and len(lists)==44 and sum(M)*72<=7*10**11
assert S%(32*H)==0 and S%H==0 and S%(2*H**2)==0 and S%(100*H)==0
def up(a,b):
    return -((-a)//b)

def expbox(x):
    # Return enclosing integers in units 1/S.
    if x<=-160*S:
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
    y=72*mu
    limit=up(4*y,S)+50
    assert 0<limit<len(xi_lo)
    if z+xi_lo[limit]>=S:
        # At Z~Poisson(y/S), Pr(Z>limit) <= exp((e−1)y/S−limit).
        return S-f-2*S//10**20,S-e
    assert 0<=y<=200*S,(y/S,limit,z/S)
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
for _ in range(8192):
    xi_lo.append(71*xi_lo[-1]//72)
    xi_hi.append(up(71*xi_hi[-1],72))

def check_integrals():
    a,b=[0]*len(lists),[0]*len(lists)
    for i in range(-7*H,7*H+1):
        x=i*S//H
        g1,g2=expbox(4*x-x*x//(2*S))
        z=-S//4-255*x//32
        z=(S if z>=8*S else cdf(z))
        l=h=0
        wt=1 if abs(i)==7*H else 2
        y1,y2=expbox(-372*x//100)
        d1,d2=expbox(-2*x//100)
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
    assert F(30000,8*H**2)+F(1,10**6)<F(min(gaps),10**6)



crossings=[0, 0, 209, 186, 169, 156, 144, 134, 125, 117, 109, 102, 96, 90, 84, 79, 74, 69, 64, 59, 55, 51, 47, 43, 39, 36, 32, 29, 25, 22, 19, 16, 13]
assert len(crossings)==33 and all(crossings[j]>crossings[j+1] for j in range(2,32))
def check_subtrees():
    G=500
    assert S%(2*G**2)==0 and S%(100*G)==0
    out=[[0]*33 for _ in lists]
    def prefix(x):
        u=v=0
        lo,hi=expbox(-372*x//100)
        dl,dh=expbox(-2*x//100)
        ans=[]
        for L,m in lists:
            u+=72*m*lo//S
            v+=up(72*m*hi,S)
            ans.append((u,v,lo,hi))
            lo,hi=lo*dl//S,up(hi*dh,S)
        return ans
    left=prefix(-8*S//10)
    for i in range(-8*G//10,4*G):
        a,b=i*S//G,(i+1)*S//G
        right=prefix(b)
        short=expbox(-372*b//100)[0]
        long=expbox(-372*a//100)[1]
        for idx in range(len(lists)):
            x,y=right[idx][0],left[idx][1]
            low=expbox(4*b-b*b//(2*S)-y)[0]*right[idx][2]//S
            high=up(expbox(4*a-a*a//(2*S)-x)[1]*left[idx][3],S)
            lo=0
            poly=[0]*33
            for j in range(32,1,-1):
                den=72*S*j
                edge=crossings[j]*(S//1000)
                lo=(S if b<=edge else -S)+71*min(x*lo,y*lo)//den
                # Save the lower polynomial value for the upward multiplication.
                poly[j]=lo
            for j in range(2,33):
                low,high=low*short//S,up(high*long,S)
                out[idx][j]+=min(poly[j]*low,poly[j]*high)//S
        left=right
    assert 7*expbox(-372*4*S//100)[1]<S
    assert 2*expbox(-344*4*S//100)[1]*10**6<3*S
    result=min(min(y[2:]) for y in out)//G
    print("Least budget integral before tail deduction, in millionths",result*10**6//S)
    assert result>8*S//10**4
W=F(71,72)
s,r=F(32,257),F(255,257)
assert s*s+r*r==1
def lower(x):return F(expbox((S*x)//1)[0],S)
def upper(x):return F(expbox(-((-S*x)//1))[1],S)
def tailupper(x):
    if x>=-6:return F(cdf(-((-S*x)//1)),S)+F(1,10**14)
    return F(2,5)*upper(-x*x/2)/(-x)
def cap(t):
    return sum(72*F(m,S)*upper(-F(l,S)*t) for l,m in lists)
def rate(t):
    return tailupper(F(1,4)+F(255,32)*t)
groups=[(60,-70),(100,-120),(180,-220),(300,-320),
        (500,-440),(800,-580),(1200,-720),(2000,-950),(2600,-1090),
        (3400,-1250),(4100,-1340),(None,-1400)]
def check_large():
    assert W**4101<F(1,2**81)
    for j in range(2,33):
        assert rate(F(crossings[j],1000))<W**j
    n=33
    gaps=[]
    for end,u in groups:
        t=F(u,1000)
        val=W**end if end else W**4100/100
        assert rate(t)<val,(n,float(rate(t)/val))
        A=F(372,100)*n-4
        z=cap(t)
        slope=A+t-F(458,100)*z
        assert slope>0,(n,float(slope))
        def interval(i):
            a,b=F(i,2000),F(i+1,2000)
            ex=(A+t)*a-b*b/2-z*(upper(F(458,100)*b)-1)
            return lower(min(ex,4))
        gap=slope*sum(interval(i) for i in range(300))/2000
        gaps.append(gap)
        assert gap>300
        if end:n=end+1
    print('Least large-count ratio, lower in hundredths',int(min(gaps)*100))
def check_eta():
    x=F('-2.20041058122')
    assert tailupper(x)<F(1,72)
    def expo(z):return -4*(1+r)*z+s*s*z*z/2
    ls=[(F(l,S),F(m,S)) for l,m in lists]
    linear=sum(72*m*lower(expo(l))*F(cdf(((x-4*s)/r-l*s)*S//1),S) for l,m in ls)
    quad=sum(2592*m*n*upper(expo(l+k)) for l,m in ls for k,n in ls)
    print('Opposite layer fraction, lower in units of 10^-23',int((linear-quad)*10**23))
    assert linear-quad>F('5.675190e-17')
def variation():
    # Use a Poisson maximum bound for the first 24 terms.
    assert 2*8*72*F(2,5)<700*W**23
    assert upper(F(1,2))/2<F(825,1000)
    for j,k,t in ((24,95,-115),(96,300,-320),(301,1024,-650)):
        z=F(t,1000)
        assert cap(z)<=F(j,2),(j,float(cap(z)))
        assert rate(z)<W**(k+1)
    def geometric(x,j):
        A=48+4608*F(3,2)
        B=80+F(4608,71)
        return x**j*((A+B*j)/(1-x)+B*x/(1-x)**2)
    small=48+4*700+sum((48+80*j+4*700)*F(400000,isqrt(j*10**12)) for j in range(1,24))
    total=10+8*22+5*1450+small+geometric(F(825,1000),24)+geometric(W,1025)
    print("Total variation less than",int(total)+1)
    assert total<30000

def check_cost():
    from pathlib import Path
    from runpy import run_path
    from contextlib import redirect_stdout
    from io import StringIO
    with redirect_stdout(StringIO()):
        env=run_path(str(Path(__file__).with_name('prices.py')))
    p,Box=env['p'],env['Box']
    eta=Box('5.675190e-17')
    q=p-(p-Box(1)/2**82)/(32*(1-eta))
    previous=p-(p-Box(1)/2**82)/(32*(1-Box('5.624084e-17')))
    assert q<Box('.238263763743146560364849')
    assert previous-q>Box('3.927e-21')
    assert q-Box('.23826376374314652415137625184414661')<Box('3.6214e-17')
    print("Upper expression",q.fmt(43))
    print("Gain vs the preceding expression", (previous-q).fmt(43))
    print("Gap from the lower estimate",(q-Box('.23826376374314652415137625184414661')).fmt(43))

if __name__=='__main__':
    check_cost()
    variation()
    check_large()
    check_eta()
    check_subtrees()
    check_integrals()
