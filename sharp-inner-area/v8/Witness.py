"""Rational certificate for a counterexample before disappearance of free arcs.

All intervals are outward rounded on an integer grid. Run without -O
using Python 3.9 or newer.
"""
from fractions import Fraction
from math import isqrt
from itertools import combinations

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

SCALE = 10**26


def decimal(z):
    n, r = divmod(abs(z), SCALE)
    return ("-" if z < 0 else "") + f"{n}.{r:026d}"


class I:
    def __init__(self, a, b=None):
        if b is None:
            a = SCALE * Fraction(a)
            self.l, self.h = a // 1, -((-a) // 1)
        else:
            assert isinstance(a, int) and isinstance(b, int) and a <= b
            self.l, self.h = a, b

    def __repr__(self):
        return f"[{decimal(self.l)}, {decimal(self.h)}]"

    def __neg__(self):
        return I(-self.h, -self.l)

    def __add__(self, b):
        b = box(b)
        return I(self.l+b.l, self.h+b.h)

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-box(b))

    def __rsub__(self, b):
        return box(b) + (-self)

    def __mul__(self, b):
        b = box(b)
        z = [x*y for x in (self.l,self.h) for y in (b.l,b.h)]
        return I(min(z) // SCALE, -((-max(z)) // SCALE))

    __rmul__ = __mul__

    def __truediv__(self, b):
        b = box(b)
        if b.h < 0:
            return (-self)/(-b)
        assert b.l > 0
        return self * I(SCALE**2//b.h, -((-SCALE**2)//b.l))

    def __rtruediv__(self, b):
        return box(b) / self

    def __lt__(self, b):
        return self.h < box(b).l


def box(a):
    return a if isinstance(a, I) else I(a)


def sqrt(a):
    a = box(a)
    assert a.l >= 0
    return I(isqrt(a.l*SCALE), 1+isqrt(a.h*SCALE))


def asin(a):
    # Series terms are nonnegative and successive ratios are < 1/4.
    assert a.l >= 0 and a < I("0.5")
    term, total = a, I(0)
    for k in range(30):
        total += term
        term = term * a * a * (2*k+1)**2 / ((2*k+2)*(2*k+3))
    return I(total.l, (total+2*term).h)


def atan_inv(n):
    # Alternating series ends after a negative term.
    x = I(1)/n
    p, total = x, I(0)
    for k in range(20):
        total += p/(2*k+1)
        p = -p*x*x
    return I(total.l, (total+p/41).h)


pi = 16*atan_inv(5)-4*atan_inv(239)


def add(a,b): return a[0]+b[0], a[1]+b[1]
def sub(a,b): return a[0]-b[0], a[1]-b[1]
def mul(a,t): return a[0]*t, a[1]*t
def rot(a): return -a[1],a[0]
def dot(a,b): return a[0]*b[0]+a[1]*b[1]
def det(a,b): return a[0]*b[1]-a[1]*b[0]
def norm(a): return sqrt(dot(a,a))
def dist(a,b): return norm(sub(a,b))


def check(R, verbose=False):
    x, q = I("0.49"), I("0.26545856")
    s, t = q+I("0.5"), I("0.5")-q
    assert R < sqrt(s*s-q*q)-q/sqrt(3)
    V = [(R,I(0)), (-R*x,R*sqrt(1-x*x)), (-R*x,-R*sqrt(1-x*x))]
    assert all(dist(a,b)<1 for a,b in combinations(V,2))
    assert R < I("0.56469187")
    assert all(dist(a,b)*I("0.56469187")/R<1 for a,b in combinations(V,2))

    # Nearer and farther intersections of each pair of circles.
    W = []
    for i in range(3):
        a, b = V[(i+1)%3],V[(i+2)%3]
        mid = mul(add(a,b),I("0.5"))
        chord = dist(a,b)
        factor = sqrt(s*s-chord*chord/4)/norm(mid)
        assert I(1)<factor
        c = mul(mid,1-factor)
        assert dist(c,V[i]) < s
        assert s < dist(mul(mid,1+factor),V[i])
        W.append(c)
    assert all(norm(w)+t < R and 2*norm(w) < s for w in W)

    # Disk intersection area via inscribed triangle and three segments.
    area = det(sub(W[1],W[0]),sub(W[2],W[0]))/2
    assert I(0)<area
    for a,b in combinations(W,2):
        z = dist(a,b)/2
        area += s*s*asin(z/s)-z*sqrt(s*s-z*z)
    ew = sqrt(s*s-3*R*R/4)-R/2
    ez = sqrt(3)*ew/2
    equilateral = 3*s*s*asin(ez/s)-3*R*ez

    # Four equal cuts. Verify wedge directions straddle each cut normal.
    sigma = (dist(W[0],W[1])-2*q)/2+I("0.000021")
    assert I(0)<sigma
    cuts, loss = [], I(0)
    for i,j in ((0,1),(1,0),(0,2),(2,0)):
        n = mul(sub(W[i],W[j]),1/dist(W[i],W[j]))
        d = dot(n,W[i])-sigma
        assert s-R < d
        cuts.append((n,d))
        u,v = sub(W[i],V[(i+1)%3]),sub(W[i],V[(i+2)%3])
        assert det(n,u)*det(n,v)<0
        for a in (u,v):
            assert I(0)<dot(n,a)
            k = det(n,a)
            loss += sigma*sigma*dot(n,a)/(2*(k if I(0)<k else -k))

    # Opposite radial points remain in the cut body.
    for a in V:
        p = mul(a,1-s/R)
        assert all(dist(p,b)<s for b in V if b is not a)
        assert all(dot(p,n)<d for n,d in cuts)

    # Enumerate possible diameter endpoints. A non-vertex cannot be an
    # endpoint since 2 max |W_i| < s and lines have no interior maximizer.
    cand = list(W)
    for n,d in cuts:
        for a in V:
            h = d-dot(n,a)
            disc = s*s-h*h
            if disc < 0:
                continue
            assert I(0)<disc
            mid = add(a,mul(n,h))
            for sign in (-1,1):
                cand.append(add(mid,mul(rot(n),sign*sqrt(disc))))
    for i,j in combinations(range(4),2):
        if i//2 == j//2:
            continue  # Opposite normals and positive line offsets.
        n,d = cuts[i]
        m,f = cuts[j]
        cand.append(mul(sub(mul(rot(n),f),mul(rot(m),d)),1/det(n,m)))
    vertices = [p for p in cand if not any(s < dist(p,a) for a in V)
                and not any(d < dot(p,n) for n,d in cuts)]
    assert len(vertices) >= 3
    for p,r in combinations(vertices,2):
        assert dist(p,r) < 2*q
    target = pi*t*t
    assert equilateral + I("0.0000002") < target
    assert target + I("0.0000002") < area - loss
    if verbose:
        print("R",R,"q",q,"t",t,"cut depth",sigma)
        print("diameter candidates",len(vertices),"diameter upper bound",
              decimal(max(dist(p,r).h for p,r in combinations(vertices,2))))
        print("equilateral residual",equilateral-target)
        print("perturbed residual lower estimate",area-loss-target)


if __name__ == "__main__":
    check(I("0.5646918"),True)

    def transition(q):
        s = q+I("0.5")
        t = I("0.5")-q
        R = sqrt(s*s-q*q)-q/sqrt(3)
        return R, 3*s*s*asin(q/s)-3*R*q-pi*t*t

    rlo, flo = transition(I("0.26545867316"))
    rhi, fhi = transition(I("0.26545867318"))
    assert flo < 0 and I(0)<fhi
    assert I("0.56469186991") < rlo and rhi < I("0.56469186993")
    print("Transition root bracket certified.")
