"""Strict sign certificates for the two remaining changes of triangle.
Run python3 -B TieBrackets.py with assertions enabled. Standard library only.
"""
from fractions import Fraction
from math import isqrt

if not __debug__:
    raise SystemExit('Enable assertions.')

S = 10**60

class I:
    """Closed interval [l/S, r/S] with integer endpoints."""
    def __init__(self, l, r):
        assert type(l) is int and type(r) is int and l <= r
        self.l, self.r = l, r

    def __neg__(self):
        return I(-self.r, -self.l)

    def __add__(self, b):
        b = interval(b)
        return I(self.l+b.l, self.r+b.r)

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-interval(b))

    def __rsub__(self, b):
        return interval(b) + (-self)

    def __mul__(self, b):
        b = interval(b)
        p = (self.l*b.l, self.l*b.r, self.r*b.l, self.r*b.r)
        return I(min(p)//S, -(-max(p)//S))

    __rmul__ = __mul__

    def __truediv__(self, b):
        b = interval(b)
        assert b.l > 0
        return self*I(S*S//b.r, -(-S*S//b.l))

    def __rtruediv__(self, b):
        return interval(b)/self

    def bounds(self, n):
        d = 10**(60-n)
        return f'[{self.l//d},{-(-self.r//d)}] * 10^(-{n})'


def interval(x):
    if isinstance(x, I):
        return x
    if isinstance(x, str):
        x = Fraction(x)*S
        assert x.denominator == 1
        return I(x.numerator, x.numerator)
    assert type(x) is int
    return I(x*S, x*S)


def root(a):
    a = interval(a)
    assert a.l > 0
    return I(isqrt(a.l*S), isqrt(a.r*S)+1)


def asin(x):
    # Two half-angles then Taylor, with a geometric tail bound.
    assert 0 < x.l <= x.r < S
    for _ in range(2):
        x = x/root(2+2*root(1-x*x))
    assert 5*x.r < S
    y = x*x
    a, term = interval(0), x
    for j in range(43):
        a = a + term
        term = term*y*(2*j+1)**2/((2*j+2)*(2*j+3))
    return 4*(a+I(0, (term/(1-y)).r))


half = interval('.5')
pi = 6*asin(half)
sqrt3 = root(3)


def sub(a,b):
    return (a[0]-b[0], a[1]-b[1])


def add(a,b):
    return (a[0]+b[0], a[1]+b[1])


def mul(x,a):
    return (x*a[0], x*a[1])


def ref(a):
    return (a[0], -a[1])


def norm2(a):
    return a[0]*a[0]+a[1]*a[1]


def det(a,b):
    return a[0]*b[1]-a[1]*b[0]


def signed_order(arcs, order):
    # Each tuple (i,k) specifies both endpoint normals of arc i, times k.
    # The specified list covers a half-turn, ending just before -N[0].
    N = []
    for i,k in order:
        P,C,_ = arcs[i]
        D = arcs[(i+1)%len(arcs)][0]
        N.extend([mul(k,sub(P,C)), mul(k,sub(D,C))])
    assert all(det(N[0], u).l > 0 for u in N[1:])
    assert all(det(a,b).l > 0 for a,b in zip(N,N[1:]))


def area(arcs):
    acc = interval(0)
    for (P,C,r),(D,_,_) in zip(arcs,arcs[1:]+arcs[:1]):
        chord = sub(D,P)
        assert det(sub(P,C), sub(D,C)).l > 0
        acc += det(C,chord)/2 + r*r*asin(root(norm2(chord))/(2*r))
    return acc


def equilateral(R,t,x,check=False):
    s = 1-t
    q = half-t
    f = root(s*s-4*q*q*x*x)+q*x/sqrt3-q*root(1-x*x)-R
    if not check:
        return f
    assert 0 < x.l <= x.r < half.l
    return q*q*(pi-6*asin(x))+3*s*s*asin(2*q*x/s)-6*q*x*R-pi*t*t


def isosceles(R,t,x,check=False):
    s = 1-t
    q = half-t
    p = root(R*R-half*half)
    Z,Y = root(s*s-4*x*x),root(q*q-x*x)
    Q = (Z-R-Y,x)
    L = (p-Q[0],-x)
    l2 = norm2(L)
    f = L[0]*root(s*s-l2)-root(l2)*(s-l2)
    if not check:
        return f
    assert 0 < x.l <= x.r < interval('.179').l
    z = sub(mul(root((s*s-l2)/l2),(x,L[0])),(0,half))
    A,B = (Z-R,2*x),sub(Q,z)
    X1,X2 = (Z-R-2*Y,0),add(Q,z)
    arcs = [(ref(A),(-R,0),s), (A,Q,q), (X2,(p,-half),s),
            (ref(B),ref(Q),q), (X1,Q,q), (B,(p,half),s), (ref(X2),ref(Q),q)]
    signed_order(arcs, [(0,1),(1,1),(5,-1),(2,1),(3,1)])
    assert (4*q*q-norm2(sub(X2,ref(X2)))).l > 0
    return area(arcs)-pi*t*t


def two_units(R,t,x,check=False):
    s = 1-t
    q = half-t
    g,j = half/R-R,root(R*R-half*half)/R
    A = (-g+root(s*s-(j+x)*(j+x)),x)
    B = (R-root(s*s-x*x),x)
    f = A[0]-B[0]-2*root(q*q-x*x)
    if not check:
        return f
    assert 0 < x.l <= x.r < q.l
    Q = ((A[0]+B[0])/2,0)
    X = (-g+root(s*s-j*j),0)
    arcs = [(X,(-g,-j),s), (A,Q,q), (B,(R,0),s),
            (ref(B),Q,q), (ref(A),(-g,j),s)]
    signed_order(arcs, [(0,1),(1,1),(4,-1),(2,1)])
    assert (4*q*q-norm2(sub(X,B))).l > 0
    return area(arcs)-pi*t*t


def scalene(R,t,z,check=False):
    s = 1-t
    q = half-t
    p = root(R*R-half*half)
    sa,ca = root((1-p/R)/2),root((1+p/R)/2)
    w = root(1-z*z)
    sh,ch = 2*z*w,1-2*z*z
    sb,cb = sa*w+ca*z,ca*w-sa*z
    X = root(s*s-R*R*cb*cb)-R*sb
    A = (X*(sb*ch+cb*sh),X*(cb*ch-sb*sh))
    V1,V2,V3 = (-R*ch,R*sh),(p,half),(p,-half)
    r = norm2(sub(A,V3))
    v = (r-s*s)/2
    B = (p-root(s*s-(v-half)*(v-half)),v)
    d = s*s-q*q+v
    f = norm2(sub(A,B))-4*q*q+v*v/d
    if not check:
        return f
    assert 0 < z.l <= z.r < (ca*(1-2*p/R)).l
    assert scalene(R,t,interval(0)).r < 0
    X3 = (X*(sa*w-ca*z), -X*(ca*w+sa*z))
    M = mul(half,add(A,B))
    W = mul(-2*v/(d+r-q*q),sub(M,V3))
    X1,X2,Q = add(B,W),add(A,W),add(M,mul(half,W))
    arcs = [(X3,V1,s), (A,Q,q), (X2,V3,s), (X1,Q,q), (B,V2,s)]
    return area(arcs)-pi*t*t


def bracket(f,lo,hi):
    # The two endpoints are certified explicitly, even if a middle
    # evaluation is undecided. Sign is increasing across the root.
    l = interval(lo).l
    r = interval(hi).r
    assert l < r
    for _ in range(147):
        m = (l+r)//2
        a = f(I(m,m))
        if a.l > 0:
            r = m
        elif a.r < 0:
            l = m
        else:
            break
    assert f(I(l,l)).r < 0 < f(I(r,r)).l
    return I(l,r)


def residual(fn,R,t):
    lo,hi,sign = {equilateral:('.49','.50',1), isosceles:('.11','.13',-1),
                  two_units:('.2665','.2668',1), scalene:('.035','.0385',1)}[fn]
    x = bracket(lambda u: sign*fn(R,t,u),lo,hi)
    return fn(R,t,x,True)


def disk_residual(R,t):
    s = 1-t
    y = R*sqrt3/2
    return 3*(s*s*(pi/3-asin(y/s))-y*(root(s*s-y*y)-R/2))-pi*t*t


def early():
    for rad,depth,sign in [
        ('.564232615414029642788465','.23477620410713106874947294757733371445',1),
        ('.564232615414029642788466','.23477620410713106874947243846667587993',-1)
    ]:
        R = interval(rad)
        # The signed shift makes the equilateral residual well separated from zero.
        t = interval(depth)-sign*interval('.0000000000000000000000000001')
        e,i = residual(equilateral,R,t),residual(isosceles,R,t)
        assert (sign*e).l > 0 and (sign*i).r < 0
        print('Early',rad,'at depth',t.bounds(38))
        print('E',e.bounds(31),'I',i.bounds(31))


def late():
    for rad,depth,sign in [
        ('.568263983087344326205567','.23274156660147227512589270370350697722',1),
        ('.568263983087344326205568','.23274156660147227512589221269343688401',-1)
    ]:
        R = interval(rad)
        u = interval(depth)
        delta = interval('.000000000000000000000000000000000001')
        t0,t1 = u-delta,u+delta
        d0,d1 = residual(two_units,R,t0),residual(two_units,R,t1)
        assert d0.l > 0 > d1.r
        sc = residual(scalene,R,I(t0.l,t1.r))
        assert (sign*sc).l > 0
        e = disk_residual(R,t1)
        assert e.r < 0
        print('Late',rad,'at depth',I(t0.l,t1.r).bounds(38))
        print('D at left',d0.bounds(39),'D at right',d1.bounds(39))
        print('S throughout',sc.bounds(31),'E upper test',e.bounds(8))

    # Both endpoints and the whole intervening radius interval. The two
    # depth bounds and the signs of G hold independently of the supplement.
    R = I(interval('.568263983087344326205567').l,
          interval('.568263983087344326205568').r)
    t0,t1 = interval('.23274156'),interval('.23274157')
    T = I(t0.l,t1.r)
    assert residual(two_units,R,t0).l > 0
    assert residual(two_units,R,t1).r < 0
    assert residual(scalene,R,t1).r < 0
    assert disk_residual(R,t1).r < 0
    assert scalene(R,T,interval(0)).r < 0
    assert scalene(R,T,interval('.035')).r < 0
    assert scalene(R,T,interval('.0385')).l > 0
    p = root(R*R-half*half)
    assert interval('.0385').r < (root((1+p/R)/2)*(1-2*p/R)).l
    print('Throughout the late radius bracket, .23274156 < tau < .23274157')
    print('The increasing root satisfies .035 < sin(h/2) < .0385 < sin(H/2)')


def depths():
    # At the smaller radius test an upper bound, at the larger a lower
    # bound. The optimal depth decreases as the radius increases.
    R0,R1 = interval('.564232615414029642788465'),interval('.564232615414029642788466')
    u,v = interval('.234776204107131068749472'),interval('.234776204107131068749473')
    assert residual(isosceles,R1,u).l > 0
    assert residual(equilateral,R0,v).r < 0
    assert residual(isosceles,R0,v).r < 0
    print('Early depth strictly inside',I(u.l,v.r).bounds(24))
    R0,R1 = interval('.568263983087344326205567'),interval('.568263983087344326205568')
    u,v = interval('.232741566601472275125892'),interval('.232741566601472275125893')
    assert residual(two_units,R1,u).l > 0
    assert residual(two_units,R0,v).r < 0
    assert residual(scalene,R0,v).r < 0
    assert disk_residual(R0,v).r < 0
    print('Late depth strictly inside',I(u.l,v.r).bounds(24))


if __name__ == '__main__':
    early()
    late()
    depths()
