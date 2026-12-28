"""The first change of maximizing contact triangle over the full depth range.

Run python3 -B Change.py next to Uniform.py and TieBrackets.py.
All tests use outward integer intervals on the same grid as TieBrackets.py.
"""
from TieBrackets import I, S, interval, root, half, sqrt3, asin, pi
from Uniform import F, isolate, param_x, param_y, equilateral, B, C

if not __debug__:
    raise SystemExit("Enable assertions.")
def data(t):
    s,q=1-t,half-t
    w=root(s-interval('.25'))
    r=1/(interval('1.5')-t+sqrt3*w)
    R=1-t*t*r
    p=root(R*R-interval('.75'))
    return w,r,R,p,r*(1+R)/(half+p)

def residual(t,info,L):
    s,q=1-t,half-t
    w,r,R,p,h=info
    f=half+L
    d=interval('.25')-t*f
    B=d*d/(s*s-d)
    x2=d*d-t*t*B
    U=root(3*(d-x2))
    Z=root(3*(s*s-4*x2))
    Y=root(3*(q*q-x2))
    return ((12*B-(1-4*f)*(1-4*f))/(Z+interval('1.5')-2*t+2*t*f)
            -(3*B-(1-2*f)*(1-2*f))/(Y+interval('.75')-2*t+t*f)
            +(3*B-4*f*f)/(U+half+d)+r+h)

def parameters(t,info):
    a,b=0,S//10
    for i in range(14):
        m=(a+b)//2
        if residual(t,info,I(m,m)).l>0: a=m
        else:b=m
    l=a
    a,b=l,S//10
    for i in range(14):
        m=(a+b)//2
        if residual(t,info,I(m,m)).r<0:b=m
        else:a=m
    assert residual(t,info,I(l,l)).l>0>residual(t,info,I(b,b)).r
    return I(l,b)

def derivative(t,info,L):
    w,r,R,p,h=info
    s,q=1-t,half-t
    y=q/2
    d=y-t*L
    A=s*s-d
    X=L+t*d/(A*(1+root(1-t*t/A)))
    x=y-t*X
    def loss(z):
        u=root(1-z*z/(q*q))
        v=root(1-4*z*z/(s*s))
        return 2*z*z*(s+2*q)/(q*q*s*s*u*v*(u+v))
    def c(z):
        return z/(2*root(z*(2*q-z))*(s*s-z))
    P=4*s*s-2*q
    m=root(3*s*s/P)
    coeff=q/(P*(1+m))
    v=q/s
    span=I((v*m).l,v.r)
    A=coeff/root(1-span*span)
    E=2*(X*loss(I(x.l,y.r))+2*L*c(I(d.l,y.r))-2*A)
    return E+(12*X-4*x*t*(2*h-r)/p)/(sqrt3*w*(sqrt3/2+w))


def endpoint(t):
    s=1-t
    q=s-half
    w,r,R,p,h=data(t)
    y=q/2
    d=isolate(lambda z:F(R/sqrt3,s,z),interval('.10'),y)
    x=param_x(s,d)
    k=root(d*(2*q-d))
    e,c=asin(2*x/s),asin(x/q)
    gamma,delta=asin(root(d/(2*q))),asin(k/root(s*s-d))
    U=s*s*(e+2*delta)-2*q*q*(2*gamma+c)-2*x*(R+p)/sqrt3-k
    E=3*s*s*asin(q/s)-q*q*pi-6*R*y/sqrt3
    return U-E


def check_signs():
    for first,last,lower,upper in [(0,1200,0,1),(1200,1800,-1,1),(1800,2200,-1,0)]:
        vals=[]
        for i in range(first,last):
            t=I(i*(S//10000),(i+1)*(S//10000))
            info=data(t)
            L=parameters(t,info)
            vals.append(derivative(t,info,L))
        a,b=min(x.l for x in vals),max(x.r for x in vals)
        assert lower*S <= a <= b <= upper*S
        if first==0:
            assert a>0
        elif first==1200:
            assert 25*max(-a,b)<S
        else:
            assert b<0
        print(first,last,'scaled derivative',I(a,b).bounds(7))
    for i in range(125,180,10):
        val=endpoint(interval(i)/1000)
        assert 100000*val.r < -S
        print(i,'/1000',val.bounds(11))
    for depth,sign in [('.198288207759216027903414',-1),
                       ('.198288207759216027903415',1)]:
        t=interval(depth)
        W=endpoint(t)
        rho=data(t)[2]/sqrt3
        assert (sign*W).l>0
        assert interval('.568579657746733948039208').r<rho.l
        assert rho.r<interval('.568579657746733948039209').l
        print(depth,'area gap',W.bounds(34),'radius',rho.bounds(27))

def parts(R,s):
    d=isolate(lambda z:F(R,s,z),interval('.10'),(s-half)/2)
    return d,param_x(s,d),param_y(R,s)

def compare():
    values=[]
    for j,cap in enumerate((56691,56742,56793,56842,56890)):
        a,b=interval('.78')+interval('.005')*j,interval('.785')+interval('.005')*j
        r=interval(cap)/100000
        assert (equilateral(b,(b-half)/2)-r).r < 0
        for i in range(4):
            u=interval('.56368')+(r-interval('.56368'))*i/4
            v=interval('.56368')+(r-interval('.56368'))*(i+1)/4
            d,x,y=parts(u,a)
            _,X,Y=parts(v,b)
            values.append(2*(3*B(a,Y)-B(b,x)-2*C(b,d)))
    assert 1000*max(v.r for v in values)<-S
    print('perimeter comparison', len(values), 'boxes')


if __name__=='__main__':
    check_signs()
    compare()
