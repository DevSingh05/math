"""First change of triangle at depths from one third to one half.
Run beside TieBrackets.py with python3 -B.
"""
from TieBrackets import I, S, interval, root, asin, half, sqrt3

if not __debug__:
    raise SystemExit("Enable assertions.")

vmax, bound = interval('.71'), interval('.288')

def T(s,q,z,derivative=False):
    a,b = root(1-z*z),root(s*s-4*q*q*z*z)
    if derivative:
        return z/(a*(1+a)*(1+a))-16*q*q*q*z/(b*(s+b)*(s+b))
    return 1/(1+a)-4*q/(s+b)

def L(s,q,z):
    return z/sqrt3+z*z*T(s,q,z)

def params(r,v):
    # r denotes epsilon throughout.
    q,m = r*r,v*v
    s = half+q
    D = s*s-q*m
    h,J = root(D),root((2-m)/D)
    X = r*m*J
    B = (s-q*m)/h+r*q*v*m*J*J*T(s,q,X)
    N = 1+2*r*v*B
    return q,m,s,D,h,J,X,B,N

def coordinate(r,v):
    *_,B,N = params(r,v)
    return v*v*B*B/N

def test(r,v,c):
    # The suffix p denotes differentiation with respect to v.
    q,m,s,D,h,J,X,B,N = params(r,v)
    if B.l<=0 or (m+X).r>=S:
        return False
    a=1+r*v*B
    Y=J*N*N/(6*B*a)
    if (v*Y).r>=half.l:
        return False
    Jp=J*v*(q/D-1/(2-m))
    Xp=r*v*(2*J+v*Jp)
    Bp=q*v/h*((s-q*m)/D-2)+r*q*m*J*((3*J+2*v*Jp)*T(s,q,X)
                                                +v*J*T(s,q,X,True)*Xp)
    Pp=B+v*Bp
    Yp=Y*(Jp/J+4*r*Pp/N-Bp/B-r*Pp/a)
    Hp=(B*B+2*v*B*Bp-2*v*r*Pp*B*B/N)/N-Yp/sqrt3 \
       -Y*(Y+2*v*Yp)*T(s,q,v*Y)-v*Y*Y*T(s,q,v*Y,True)*(Y+v*Yp)
    upper=c/sqrt3+c*c*v*T(s,q,c*v)-v*B*B/N
    return Pp.l>0 and Hp.l>0 and upper.l>0

def bisect(x):
    m=(x.l+x.r)//2
    return I(x.l,m),I(m,x.r)

def cover(r,v,c,k=0):
    if test(r,v,c):
        return 1,k
    assert k<30,(r.bounds(8),v.bounds(8))
    pairs=[(x,v) for x in bisect(r)] if 2*(r.r-r.l)>v.r-v.l else [(r,x) for x in bisect(v)]
    (a,b),(d,e) = [cover(x,y,c,k+1) for x,y in pairs]
    return a+d,max(b,e)

def rectangle():
    strips = [(0,'.25','.80'),('.25','.35','.75'),('.35','.409','.73')]
    for a,b,c in strips:
        r=I(interval(a).l,interval(b).r)
        c=interval(c)
        print("epsilon",a,b,"leaves and depth",cover(r,I(0,vmax.r),c))
    assert 8*(asin(half)-half).r<interval('.189').l
    for i in range(409):
        r=I(i*S//1000,(i+1)*S//1000)
        q=r*r
        s=half+q
        c=interval('.80' if i<250 else '.75' if i<350 else '.73')
        end=L(s,q,half)
        assert bound.r<end.l and end.r<coordinate(r,vmax).l
        assert (2*(half-q)/(3*root(2)*s*s)
                 -6*c*c*c*(interval('.189')-4*q*q/(6*s*s))).l>0

def solve(f,a):
    # Check both final signs on the entire strip.
    def bis(side):
        l,h = 0,a.r
        for _ in range(22):
            m=(l+h)//2
            x=f(I(m,m))
            if (x.l if side else x.r)>0:
                h=m
            else:
                l=m
        return h if side else l
    lo,hi=bis(False),bis(True)
    assert f(I(lo,lo)).r<0<f(I(hi,hi)).l
    return I(lo,hi)

def A(x):
    # (arcsin(x)-x)/x^3, including at zero.
    assert 0<=x.l<=x.r<half.r
    y=x*x
    acc,term=interval(0),interval(1)/6
    for j in range(1,18):
        acc=acc+term
        term=term*y*(2*j+1)**2/((2*j+2)*(2*j+3))
    return acc+I(0,(term/(1-y)).r)

def parameters(r):
    q=r*r
    v=solve(lambda v:coordinate(r,v)-bound,vmax)
    z=solve(lambda z:L(half+q,q,z)-bound,half)
    return v,z

def gap(r,v,z):
    q,m,s,D,h,J,X,B,N=params(r,v)
    K=v*root(2-m)
    E=24*q*z*z*z/s*A(2*q*z/s)+6*z*(1-bound)-6*asin(z)
    U=8*q*X*X*X/s*A(2*q*X/s)+2*q*s*s*K*K*K/(h*h*h)*A(q*K/h) \
      -4*asin(v/root(2))-2*X*X*X*A(X)-2*v*m*J*B+K*(2+2*s*m/(h*(s+h)))
    return U-E

def derivative(r,v,z):
    # Derivative of the area difference along lambda = .288, divided by q.
    q,m,s,D,h,J,X,B,N=params(r,v)
    K=v*root(2-m)
    def V(x):
        return 2*x*x*x*(A(x)-4*q*q/(s*s)*A(2*q*x/s))
    C=2*asin(v/root(2))-s*K/h-s*q*q*K*K*K/(h*h*h)*A(q*K/h)
    ds=2*(3*V(z)-V(X)-2*C)
    dr=12*z-2*v*J*N*N/(B*(1+r*v*B))
    return ds+bound*dr

def edge():
    direct,mvt=0,0
    for i in range(409):
        r=I(i*S//1000,(i+1)*S//1000)
        vz=parameters(r)
        if gap(r,*vz).l>0:
            direct+=1
            continue
        mid=I((r.l+r.r)//2,(r.l+r.r)//2)
        g=gap(mid,*parameters(mid))
        d=derivative(r,*vz)
        q=r*r
        loss=I(0,max(-d.l,d.r))*q*I(0,q.r-q.l)
        assert (mid*mid*mid*mid*g-loss).l>0
        mvt+=1
    print("positive at .288 by direct evaluation and derivative bound",direct,mvt)

if __name__=='__main__':
    rectangle()
    edge()
