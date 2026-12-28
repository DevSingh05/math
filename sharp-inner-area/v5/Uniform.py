"""Uniform equilateral threshold. Run beside TieBrackets.py with python3 -B."""
from TieBrackets import I, S, interval, root, asin, half, sqrt3

if not __debug__:
    raise SystemExit("Enable assertions.")

Rmin, Rmax = interval('.56'), interval('.56636')
Smin, Smax = interval('.75'), interval('.78')
Dmin, Dmax = interval('.112'), interval('.136')


def isolate(f, a, b):
    # Only the two final signs are used in the proof.
    lo, hi = a.l, b.r
    for _ in range(120):
        m = (lo+hi)//2
        if f(I(m,m)).l > 0:
            hi = m
        else:
            lo = m
    assert f(I(lo,lo)).r < 0 < f(I(hi,hi)).l
    return I(lo,hi)


def equilateral(s,y):
    q = s-half
    return root(s*s-4*y*y) + y/sqrt3 - root(q*q-y*y)


def param_y(R,s):
    # Continue y monotonically as q/2 beyond the equilateral transition.
    end = (s-half)/2
    if (equilateral(s,end)-R).r < 0:
        return end
    assert (equilateral(s,end)-R).l > 0
    return isolate(lambda y: equilateral(s,y)-R, interval(0), end)


def param_x(s,d):
    return d*root((2*s-1-d)/(s*s-d))


def F(R,s,d):
    q, x = s-half, param_x(s,d)
    u = (s-d)*root(d/(s*s-d))
    return u+root(s*s-4*x*x)-root(q*q-x*x)-R-root(R*R-half*half)


def parameters(R,s):
    d = isolate(lambda z: F(R,s,z),Dmin,Dmax)
    return d, param_x(s,d), param_y(R,s)


def B(s,z):
    q = s-half
    return 2*q*asin(z/q)-s*asin(2*z/s)


def C(s,d):
    r = 2*s-1
    return r*asin(root(d/r))-s*asin(root(d*(r-d)/(s*s-d)))


def slopes():
    assert F(Rmin,Smin,Dmin).r < 0 < F(Rmax,Smax,Dmax).l
    dr, ds = [], []
    a = Smin
    for bound in ('.56341','.56404','.56464','.56523','.56580','.56636'):
        b, cap = a+interval('.005'), interval(bound)
        assert (equilateral(b,(b-half)/2)-cap).r < 0
        h = (a-half)/2
        assert F(cap,b,h if h.r <= Dmax.l else Dmax).l > 0
        grid = [Rmin+(cap-Rmin)*j/4 for j in range(5)]
        for u,v in zip(grid, grid[1:]):
            d,x,y = parameters(u,a)
            _,X,Y = parameters(v,b)
            dr.append((12*y - 4*X*(1+u/root(u*u-half*half))).l)
            ds.append((2*(3*B(a,Y) - B(b,x) - 2*C(b,d))).r)
        a = b
    assert a.l == a.r == Smax.l
    assert min(dr) > interval('.004').r
    assert max(ds) < -interval('.002').r
    print(len(dr), 'boxes. 10^6 times derivative bounds, rounded outwards')
    print('Delta_R >=', min(dr)*10**6//S, 'Delta_s <=', -(-max(ds)*10**6//S))


def gap(R,s):
    q, p = s-half, root(R*R-half*half)
    assert (equilateral(s,q/2)-R).l > 0
    d,x,y = parameters(R,s)
    k = root(d*(2*q-d))
    e, c = asin(2*x/s), asin(x/q)
    gamma, delta = asin(root(d/(2*q))), asin(k/root(s*s-d))
    # Subtract the common pi*q^2 before evaluating either area.
    U = s*s*(e+2*delta)-2*q*q*(2*gamma+c)-2*x*(R+p)-k
    E = 3*s*s*asin(2*y/s)-6*q*q*asin(y/q)-6*R*y
    return U-E


if __name__ == '__main__':
    slopes()
    assert equilateral(Smax,interval('.4755')*(Smax-half)).l > interval('.563').r
    assert gap(Rmin,Smin).r < 0
    # A staircase strictly below the transition. This sign test needs no
    # classification of the other contact triples at the transition.
    step = interval('.0015')
    a = Smin
    for _ in range(20):
        b = a+step
        assert gap(equilateral(a,(a-half)/2),b).l > interval('.000004').r
        a = b
    assert a.l == a.r == Smax.l
    print('All 20 stepped lower bounds at the transition exceed 4e-6')
    for depth,left,right in [
        ('.25','.562074373170543029133108','.562074373170543029133109'),
        ('.24','.563515983846338595613209','.563515983846338595613210'),
        ('.22','.566128614639194048965341','.566128614639194048965342')
    ]:
        s = 1-interval(depth)
        L, H = gap(interval(left),s), gap(interval(right),s)
        assert L.r < 0 < H.l
        print('t =',depth, 'left',left,L.bounds(30),'right',right,H.bounds(30))
