"""First transition of the Cheeger minimum, using the project's bracket.py."""
from contextlib import redirect_stdout
from io import StringIO

with redirect_stdout(StringIO()):
    from bracket import Q, Box, interval, arcsin, half, pi, root3

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def I(a, b=None):
    return Box(Q(a), Q(a if b is None else b))


S0, S1 = I('.764'), I('.766')
R0, R1 = I('.5618'), I('.5646918')
D0, D1 = I('.119'), I('.1282')


def symmetric(s, d):
    q = s-half
    A, D = 2*q-d, s*s-d
    x = d*(A/D).root()
    u = (s-d)*(d/D).root()
    k = (d*A).root()
    Z = (s*s-4*x*x).root()
    Y = (q*q-x*x).root()
    return x, u, k, Z, Y


def F(R, s, d):
    x, u, k, Z, Y = symmetric(s, d)
    return u+Z-Y-R-(R*R-half*half).root()


def uniform_checks():
    s, d = Box(S0.lo, S1.hi), Box(D0.lo, D1.hi)
    q, A, D = s-half, 2*s-1-d, s*s-d
    x, u, k, Z, Y = symmetric(s, d)
    xd = (A/D).root()*(1-d*(1-s)*(1-s)/(2*A*D))
    ud = u*(half/d-1/(s-d)+half/D)
    xs = x*(1/A-s/D)
    us = u*(1/(s-d)-s/D)
    assert min(xd.lo, xs.lo) > 0
    assert (ud+x*xd*(1/Y-4/Z)).lo > 0
    assert (us+s/Z-q/Y+x*xs*(1/Y-4/Z)).hi < 0
    assert F(R0, S0, D0).hi < 0 < F(R1, S1, D1).lo
    assert (x+d-q).hi < 0 and (u-k).lo > 0 and (k-2*q*u).lo > 0
    assert (1-(1-s)*(1-s)/D).hi < 1  # (x/d)^2
    # (2q-d)/(s^2-d) increases in s and decreases in d.
    assert ((2*S0-1-D1)/(S0*S0-D1)).lo > Q('.87')
    for h in (D0,D1):
        assert (4*(S0-half-h+(I('.528')*h-I('.13')*h*h).root())).lo > Q('1.566')
    print("Uniform geometry, implicit derivatives and perimeter verified")


def equi_radius(s, y):
    q = s-half
    return (s*s-4*y*y).root()+y/root3-(q*q-y*y).root()


def slopes():
    a = R0
    for right, lower_y, upper_d in [
        ('.5622', '.12553', '.12052'),
        ('.5626', '.12647', '.12172'),
        ('.5630', '.12742', '.12293'),
        ('.5634', '.12838', '.12414'),
        ('.5638', '.12933', '.12536'),
        ('.5642', '.13028', '.12659'),
        ('.5646', '.13124', '.12783'),
        ('.5646918', '.13200', '.12812'),
    ]:
        b, y, d = I(right), I(lower_y), I(upper_d)
        assert a.hi < b.lo and D0.hi < d.lo <= d.hi < D1.lo
        assert 0 < y.lo <= y.hi <= (S0.lo-half.hi)/2
        assert equi_radius(S0,y).hi < a.lo
        assert F(b,S1,d).lo > 0
        x = symmetric(S1,d)[0]
        m = 4*x*(1+a/(a*a-half*half).root())
        X = (S0*S0-3*b*b/4).root()-b/2
        for n in (12*y, 3*root3*X):
            assert (n*(I('1.566')/pi+I('.468'))-m).lo > Q('.006')
        a = b
    assert a.lo == R1.hi
    print("Both equilateral branches verified on all eight strips")


def isolate(f, left, right):
    lo, hi = left.lo, right.hi
    for _ in range(60):
        mid = (lo+hi)/2
        if f(interval(mid)).lo > 0:
            hi = mid
        else:
            lo = mid
    assert f(interval(lo)).hi < 0 < f(interval(hi)).lo
    return Box(lo,hi)


def equi(R,s):
    q = s-half
    assert equi_radius(s,q/2).lo > R.hi
    y = isolate(lambda z: equi_radius(s,z)-R, I(0), q/2)
    return q*q*(pi-6*arcsin(y/q))+3*s*s*arcsin(2*y/s)-6*R*y


def one_unit(R,s):
    q = s-half
    d = isolate(lambda z: F(R,s,z), D0, D1)
    x, u, k, Z, Y = symmetric(s,d)
    e, c, b = arcsin(2*x/s), arcsin(x/q), arcsin((q-d)/q)
    i, j = arcsin((u-k)/s), arcsin((u+k)/s)
    p = (R*R-half*half).root()
    return s*s*(e+j-i)+2*q*q*(b-c)-2*x*(R+p)-k


uniform_checks()
slopes()
assert (equi(R0,S0)-pi*(1-S0)*(1-S0)).hi < 0
assert (equi(R1,S1)-pi*(1-S1)*(1-S1)).lo > 0
print("Equilateral root lies in the depth strip")
for radius, depth, sign in [
    ('.56423261541402', '.23477620410713586', -1),
    ('.56423261541404', '.23477620410712592',  1),
]:
    R, t = I(radius), I(depth)
    er = equi(R,1-t)-pi*t*t
    sr = one_unit(R,1-t)-pi*t*t
    assert (sign*er).hi < 0 < (sign*sr).lo
    print("R =", radius, "t =", depth, "equilateral", er.bounds(19), "one unit", sr.bounds(19))

for radius, depth, sign in [
    ('.56423261541404', '.23477620410712',  1),
    ('.56423261541402', '.23477620410714', -1),
]:
    R, t = I(radius), I(depth)
    er = equi(R,1-t)-pi*t*t
    assert (sign*er).lo > 0
    print("R =", radius, "t =", depth, "equilateral", er.bounds(19))
