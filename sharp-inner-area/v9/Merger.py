"""Area comparison at the zero of G(0). Run alongside TieBrackets.py."""
import TieBrackets as A
from TieBrackets import interval as exact, root, half, I, S, asin


def iso(R,t,derivative=False):
    s,q=1-t,half-t
    p=root(R*R-half*half)
    j=p/R
    u,c=root((1-j)/2), root((1+j)/2)
    B=root(s*s-R*R*c*c)
    T=root(s*s-half*half)
    X,Z=B-R*u,T-p
    Y=X*c
    G=X*X+Z*Z+2*u*X*Z-4*q*q
    if not derivative:
        return G
    jR=1/(4*p*R*R)
    uR=-jR/(4*u)
    XR=-(R+X*(u+R*uR))/B
    GR=2*(X+u*Z)*XR-2*(Z+u*X)*R/p+2*uR*X*Z
    Gs=2*(X+u*Z)*s/B+2*(Z+u*X)*s/T-8*q
    return GR,Gs,X,u,Z,Y,j,jR,p


def boundary(R,t,k,derivative=False):
    s,q=1-t,half-t
    j=root(R*R-half*half)/R
    y=root(q*q-k*k)
    W,T=root(s*s-(j+y)*(j+y)),root(s*s-y*y)
    F=W+T-half/R-2*k
    if not derivative:
        return F
    return k*((j+y)/W+y/T)/y-2,y


def mid(v):
    return I((v.l+v.r)//2,(v.l+v.r)//2)


def solve(f,df,a,b):
    lo,hi=exact(a),exact(b)
    assert f(lo).l>0>f(hi).r
    X=I(lo.l,hi.r)
    for _ in range(5):
        m=mid(X)
        bnd=m+f(m)/(-df(X))
        X=I(max(X.l,bnd.l),min(X.r,bnd.r))
    return X


def slope(R,t,X,u,Y,p):
    s=1-t
    T=root(s*s-half*half)
    x=X*u
    k=3-2*Y+(x-p)/T
    Xh=-R*Y/(2*(X+R*u))
    xh=Xh*u+3*Y/2
    yh=Xh*(Y/X)-3*x/2
    return (2*T+k*(x-p))*xh+(k*(Y+half)-1)*yh


def derivative(t,coefficient=False):
    R=solve(lambda R:iso(R,t),lambda R:iso(R,t,True)[0],'.553','.5665')
    GR,Gs,X,u,Z,Y,j,jR,p=iso(R,t,True)
    assert GR.r<0 and Gs.l>0
    if t.l>=285*S//1000:
        assert slope(R,t,X,u,Y,p).r<0
    Rt=-Gs/(-GR)
    k=solve(lambda k:boundary(R,t,k),lambda k:boundary(R,t,k,True)[0],'.018','.025')
    y=boundary(R,t,k,True)[1]
    A.two_units(R,t,y,True)
    s,q=1-t,half-t
    U,W=root(s*s-j*j),root(s*s-(j+y)*(j+y))
    PI=2*s*(asin(Y/s)+2*asin(q/s))
    PD=4*s*asin(root((U-W)*(U-W)+y*y)/(2*s))+2*s*asin(y/s)+4*q*asin(k/q)
    TI=-2*(1+R/p)*Y
    TD=y/(R*R)+2*jR*(W-U)
    value=PI-PD+Rt*(TD-TI)
    return value/(TD-TI) if coefficient else value


def signs(t):
    t=exact(t)
    R=A.bracket(lambda r:-iso(r,t),'.553','.5665')
    _,_,X,u,Z,Y,j,jR,p=iso(R,t,True)
    y=A.bracket(lambda y:A.two_units(R,t,y),'.238','.2398')
    s,q=1-t,half-t
    D=A.two_units(R,t,y,True)+A.pi*t*t
    B=s*s*(asin(Y/s)+2*asin(q/s))-(R+p)*Y-half*(X*u+Z)
    return R,D-B


if __name__=='__main__':
    lo=10*S
    for i in range(6667):
        a=S//4+S*i//80000
        d=derivative(I(a,a+S//80000))
        lo=min(lo,d.l)
    assert lo>S//4000
    print('6667 boxes, lower derivative bound',lo,'/',S,flush=True)
    a,b='.260186925507777594496505','.260186925507777594496506'
    for t,sign in ((a,-1),(b,1)):
        R,d=signs(t)
        assert (sign*d).l>0
        assert exact('.564775826508268281670186').l<R.l<=R.r<exact('.564775826508268281670187').l
        print(t,R.bounds(26),d.bounds(34))
    C=derivative(I(exact(a).l,exact(b).r),coefficient=True)
    assert exact('.01791434857227916640').l<C.l<=C.r<exact('.01791434857227916641').l
    print('Coefficient',C.bounds(24))
