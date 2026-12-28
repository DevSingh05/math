"""Strict interval checks for two symmetric triangles. Python 3.9+.
Run python3 -B Double.py beside TieBrackets.py with assertions enabled."""
from TieBrackets import I, S, root, interval as num, half as H
if not __debug__:
    raise SystemExit("Enable assertions.")

def sq(x): return x*x
def iv(a,b): return I(num(a).l,num(b).r)
def mid(x): return I((x.l+x.r)//2,(x.l+x.r)//2)

def data(e,z,mode=''):
    q=e*e
    s=H+q
    ymax=2*s/(e+root(q+4*sq(s)))
    y=z*ymax
    if mode=='low':
        y=num('.558')+e*(num('.26')+num('.15')*e)
        assert (ymax-y).l>0
    Y=y*y
    C=root(s*s-q*Y)
    B=root(2-Y)/C
    X=e*Y*B
    k=root(2-Y)
    Z=root(s*s-4*sq(q*X))
    h=root(1-X*X)
    M=(s-q*Y)/C+e*q*y*Y*B*B*(1/(1+h)-4*q/(s+Z))
    m=e*q*Y*(2-Y)/(C*(s-q*Y+C))-q*y*Y*B*B*(1/(1+h)-4*q/(s+Z))
    T=H+e*y*M
    N=M*(1+e*y*M)/(2*T)
    n=(1+N)*(m+y*M*M/(2*T))
    r=y*N
    R=H+q*Y*M*M/(2*T)
    J=root(s*s-q*sq(r/R))
    j2=(1+q-sq(r/R))/(J+H)
    R2=r*r/(R+H)
    R3=2*R2/R
    # T=R+p, r=p/e, y=sqrt(d/q), M=(T-.5)/(ey), N=r/y
    # m=(1-M)/e, n=(1-N^2)/e, J=.5+q*j2, R=.5+q*R2, 1/R=2-q*R3.
    assert (s-q*Y).l>0 and M.l>0
    assert (k-2*e*(s-q*Y)/C).l>0
    assert (1-e*B).l>0
    def params(alpha):
        a=1+e*alpha
        b=1-r*r*a
        K=root(a*(1+b))
        l=1/R+e*K
        W=root(s*s-q*sq(r*l))
        V=root(s*s-sq(q*r*K))
        return a,b,K,l,W,V
    def func(alpha):
        a,b,K,l,W,V=params(alpha)
        w2=(1+q-sq(r*l))/(W+H)
        return 2*alpha-((K-e*R3)*(2+l)-4*e*(1+w2))/(s+W)-e*R2*(2*R+2)/(R*(R+H))-e*K*K/(s+V)
    def deriv(alpha):
        a,b,K,l,W,V=params(alpha)
        return 2-e*b/K*(l/W+e*K/V)
    A=2*root(2-r*r)+(2+2*r*r)*e
    A=I(A.l-S//2,A.r+S//2)
    # Strict inclusion of the Newton interval proves existence.
    for step in range(5):
        c=mid(A)
        d=deriv(A)
        v=c-func(c)/d
        if v.l>A.l and v.r<A.r:break
        A=I(min(v.l,A.l)-S//200,max(v.r,A.r)+S//200)
    else:raise AssertionError('no bracket')
    for step in range(2):
        A=v
        c=mid(A)
        v=c-func(c)/deriv(A)
        v=I(max(v.l,A.l),min(v.r,A.r))
    a,b,K,l,W,V=params(v)
    w2=(1+q-sq(r*l))/(W+H)
    # b>0 whenever y<ymax or e>0 since y^2*(1+eB)<=1
    assert b.l>0 or (B-N*N*v+n).l>0
    assert (K-2*e/R).l>0 and (1-e*R*K).l>0
    A=e*K*(2/R+e*K)/(J+W)
    assert (3*K*K-4*b*A-r*r*A*A).l>0
    # Cx=(B/2-K)/e and G=(D-U)_R/(e q r).
    Cx=(-4*e*K*K*(1+q-Y)-v*(2-r*r*(1+a))-Y*n)/(4*sq(C)*(B/2+K))
    G=(4*e*r*r*B*T+B*y*M+Cx+K*n-K*N*N*(K/2-e*R3-2*e*(j2+w2))/(J+W))/(sq(R)*sq(N))
    if e.l>0:
        GG=(4*B*T/sq(N)+K/sq(R)*(1-(1/R+e*K/2)/(J+W)))/e
        G=I(max(G.l,GG.l),min(G.r,GG.r))
    if mode:
        return dict(M=M,m=m,e=e,r=r,y=y,C=C,Y=Y,k=k,v=v,N=N,K=K,b=b,J=J,W=W,
                    w2=w2,j2=j2,R=R,R2=R2,s=s,B=B,X=X,q=q)
    return r,G

def count(test,box,weights):
    stack=[box]
    leaves=0
    while stack:
        box=stack.pop()
        try:
            if test(*box):
                leaves+=1
                continue
        except AssertionError:
            pass
        j=max(range(len(box)),key=lambda j:weights[j]*(box[j].r-box[j].l))
        a=box[j]
        c=(a.l+a.r)//2
        if a.r-a.l<1000000:
            print([v.bounds(8) for v in box])
            raise RuntimeError(test(*box))
        for v in [I(a.l,c),I(c,a.r)]:
            stack.append(box[:j]+[v]+box[j+1:])
    return leaves

E=iv(0,'.40825')
def tst(e,z):
    r,G=data(e,z)
    return (r.r<5*S//10 or G.l>0) and (r.l>5*S//10 or (G+num('7.3')-num('19.4')*r).r<0)


class Pair:
    """Value, value at zero, and first divided difference in e at fixed y, alpha."""
    def __init__(self,x,x0=None,t=None):
        self.x=x
        self.x0=x if x0 is None else x0
        self.t=num(0) if t is None else t
    def __add__(a,b):
        if not isinstance(b,Pair):b=Pair(b)
        return Pair(a.x+b.x,a.x0+b.x0,a.t+b.t)
    __radd__=__add__
    def __neg__(a):return Pair(-a.x,-a.x0,-a.t)
    def __sub__(a,b):return a+(-b)
    def __rsub__(a,b):return -a+b
    def __mul__(a,b):
        if not isinstance(b,Pair):b=Pair(b)
        return Pair(a.x*b.x,a.x0*b.x0,a.x*b.t+a.t*b.x0)
    __rmul__=__mul__
    def __truediv__(a,b):
        if not isinstance(b,Pair):b=Pair(b)
        return Pair(a.x/b.x,a.x0/b.x0,(a.t-a.x0*b.t/b.x0)/b.x)
    def __rtruediv__(a,b):return Pair(b)/a
    def sqrt(a):
        x=root(a.x);x0=root(a.x0)
        return Pair(x,x0,a.t/(x+x0))

def arc3(x):
    # (asin x - x)/x^3
    z=I(max(0,x.l,-x.r),max(-x.l,x.r))
    y=z*z
    assert y.r < S
    v=num(1)/6
    t=v
    for i in range(1,9):
        t=t*y*sq(2*i+1)/((2*i+2)*(2*i+3))
        v+=t
    return v+I(0,(t*y/(1-y)).r)

def gap(M,m,e,r,y,C,Y,k,v,N,K,b,J,W,w2,j2,R,R2,s,B,X,q):
    # (D-U)/(q^2 e), with alpha denoted by v.
    E=Pair(e,num(0),num(1))
    Q=Pair(q,num(0),e)
    Np=Pair(N,num(1),-y*sq(M)/(1+2*e*y*M)-m)
    Mp=Pair(M,num(1),-m)
    Rp=Pair(R,H,e*R2)
    Cp=Pair(C,H,e*(1+q-Y)/(C+H))
    sp=Q+H
    rp=Np*y
    ap=1+E*v
    bp=1-rp*rp*ap
    kp=(ap*(1+bp)).sqrt()
    P=(2/Rp+E*kp)/Pair(J+W,num(1),e*(w2+j2))
    L=(1+Q*sq(rp*P)).sqrt()
    DU=rp*kp*(2+sq(rp)*(1/(Rp*(Rp+H))+sp*P*P/(1+L)-P/Rp))
    UU=(E-Mp*y)*2*Y*k/Cp+(1+sp*Y/(Cp*(sp+Cp)))*2*y*k
    # sin((asin(b)-asin(1-Y))/2)=e*z.
    z=bp.t/root(2+2*(-b*(1-Y)+r*K*y*k))
    Arcs=4*z*(1+sq(e*z)*arc3(e*z))+2*Y*B*(1+sq(X)*arc3(X))
    A=y*k/C
    D3=e*sq(r*K)*r*K/s*(sq(L.x)*L.x/4*arc3(q*r*K*L.x/(2*s))+arc3(q*r*K/s))
    U3=e/s*(8*sq(X)*X*arc3(2*q*X/s)+2*sq(s*A)*s*A*arc3(q*A))
    return DU.t-UU.t+Arcs+D3-U3

def check(e,mode):
    d=data(e,num(1),mode)
    g=gap(**d)
    if mode=='low':
        return (d['r']-num('.55')).l>0 and g.r<0
    return g.l>0


if __name__=='__main__':
    print('Derivative and arcs',count(tst,[E,iv(0,1)],(3,1)),flush=True)
    for mode in ['full','low']:
        print('Area',mode,count(lambda e:check(e,mode),[E],(1,)),flush=True)
