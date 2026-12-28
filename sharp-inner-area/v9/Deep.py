"""Exact radius comparisons at depths from one quarter to one third."""
from TieBrackets import I,S,interval as num,root,half,asin,pi,sqrt3
from Uniform import F,param_x

if not __debug__:
    raise SystemExit("Enable assertions.")
def both(R,s,rate=False):
    q=s-half
    p=root(R*R-half*half)
    j=p/R
    l=root((1-j)/2)
    B=root(s*s-R*R*(1+j)/2)
    X=B-R*l
    V=root(s*s-half*half)
    Y=V-p
    g=X*X+Y*Y+2*l*X*Y-4*q*q
    c=1-2*j*j
    W=root(s*s-j*j)
    A=W-R*c
    e=2*j*c*A/R
    v=-(1-4*j*j)*A/(2*R)
    d=s-half*half+v
    h=4*(e*e-q*q)+v*v/d
    if not rate:
        return g,h
    jp=1/(4*R*R*p)
    lp=-jp/(4*l)
    xr=-(R+X*(l+R*lp))/B
    gs=2*(X+l*Y)*s/B+2*(Y+l*X)*s/V-8*q
    gr=2*(X+l*Y)*xr-2*(Y+l*X)*R/p+2*lp*X*Y
    def slope(ds,dr):
        dj=jp*dr
        dc=-4*j*dj
        da=(s*ds-j*dj)/W-dr*c-R*dc
        de=2*(dj*c*A+j*dc*A+j*c*da)/R-e*dr/R
        dv=(8*j*dj*A-(1-4*j*j)*da)/(2*R)-v*dr/R
        return 8*(e*de-q*ds)+2*v*dv/d-(v/d)*(v/d)*(ds+dv)
    return gr,gs,slope(0,1),slope(1,0)

def inside(f,df,a,b):
    a,b=num(a),num(b)
    assert f(a).l>0>f(b).r
    X=I(a.l,b.r)
    for _ in range(5):
        m=(X.l+X.r)//2
        z=I(m,m)
        B=z+f(z)/(-df(X))
        X=I(max(B.l,X.l),min(B.r,X.r))
    return X

def rho(s):
    return root(s-half*half)-(s-half)/sqrt3

def crossing(s):
    return inside(lambda R:both(R,s)[0],lambda R:both(R,s,True)[0],'.553','.567')


def fi(R,s,d):
    x=param_x(s,d)
    q=s-half
    xd=root((2*q-d)/(s*s-d))*(1-d*(1-s)*(1-s)/(2*(2*q-d)*(s*s-d)))
    u=(s-d)*root(d/(s*s-d))
    return (1-2*x*xd)/(2*u)+x*xd*(1/root(q*q-x*x)-4/root(s*s-4*x*x))

def circle(R,s,k):
    q=s-half
    j=root(R*R-half*half)/R
    y=root(q*q-k*k)
    W,V=root(s*s-(j+y)*(j+y)),root(s*s-y*y)
    return W+V-half/R-2*k, k*((j+y)/W+y/V)/y-2

def verify(R,s,area=False):
    k=inside(lambda h:circle(R,s,h)[0],lambda h:circle(R,s,h)[1],'.016','.057')
    d=inside(lambda d:-F(R,s,d),lambda d:-fi(R,s,d),'.065','.135')
    x=param_x(s,d)
    p=root(R*R-half*half); j=p/R; q=s-half
    y=root(q*q-k*k)
    U=root(s*s-j*j)
    W,V=root(s*s-(j+y)*(j+y)),root(s*s-y*y)
    assert min((y-2*q*j).l,(4*q*q-(U-half/R+V)*(U-half/R+V)-y*y).l)>0
    dr=y/(R*R)-(U-W)/(2*R*R*p)+4*x*(1+R/p)
    if not area:return dr
    z=root(d*(2*q-d))
    AI=s*s*(asin(2*x/s)+2*asin(z/root(s*s-d)))+q*q*(pi-4*asin(root(d/(2*q)))-2*asin(x/q))-2*x*(R+p)-z
    AD=s*s*(2*asin(root((U-W)*(U-W)+y*y)/(2*s))+asin(y/s))+2*q*q*asin(k/q)-half*y/R+j*(W-U)
    return AD-AI

def tables():
    slopes=[]
    for i in range(6666,7500):
        s=I(i*S//10000,(i+1)*S//10000)
        rr=crossing(s)
        gr,gs,hr,hs=both(rr,s,True)
        assert gs.l>0>gr.r and (hs+hr*gs/(-gr)).l>0
        q=s-half
        end=s*s/(root(s-half*half)+2*q*root(s*s-half*half))
        P=rho(s)
        assert rr.l>P.r and rr.r<end.l
        left=P-num('.004')
        assert left.l>num('.54').r
        assert both(left,s)[1].l>0>both(end,s)[1].r
        a,b=left.l,rr.r
        for k in range(16):
            R=I(a+(b-a)*k//16,a-(-(b-a)*(k+1)//16))
            d=verify(R,s)
            assert d.l>S//100 and d.r<S//4,(i,k,d.bounds(10))
            slopes.append(d)
        m=num(i*2+1)/20000 if i>6666 else num(2)/3
        assert verify(rho(m),m,True).r < -S//5000
    print('834 strips, scaled derivative bounds',I(min(v.l for v in slopes),max(v.r for v in slopes)).bounds(9))

if __name__=='__main__':
    tables()

def examples():
    for n,sign in [(250096789631451106024347,1),
                   (250096789631451106024348,-1)]:
        s=1-num(n)/10**24
        R=crossing(s)
        val=both(R,s)[1]
        assert (sign*val).l>0
        assert num('.565910302122808924923430').r<R.l<=R.r<num('.565910302122808924923431').l
        print('t',n,'* 10^(-24), R',R.bounds(30),'G(H)',val.bounds(34))
    s=num(2)/3
    for n,sign in [(551884150253327962959048,-1),
                   (551884150253327962959049,1)]:
        R=num(n)/10**24
        assert rho(s).r<R.l<=R.r<crossing(s).l
        v=verify(R,s,True)
        assert (sign*v).l>0
        print('t=1/3, R',n,'* 10^(-24), area difference',v.bounds(34))

if __name__=='__main__':
    examples()
