"""Concavity test for the remaining angle with one unit chord."""

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
from math import isqrt

F = 10**15


class I:
    def __init__(s, l, r):
        s.l = l
        s.r = r

    def __neg__(s):
        return I(-s.r, -s.l)

    def __add__(s, a):
        if type(a) == int:
            a = I(a * F, a * F)
        return I(s.l + a.l, s.r + a.r)

    __radd__ = __add__

    def __sub__(s, a):
        return s + (-a)

    def __rsub__(s, a):
        return (-s) + a

    def __mul__(s, a):
        if type(a) == int:
            a = I(a * F, a * F)
        z = [s.l * a.l, s.l * a.r, s.r * a.l, s.r * a.r]
        return I(min(z) // F, -(-max(z) // F))

    __rmul__ = __mul__

    def inv(s):
        assert s.l > 0
        return I(F**2 // s.r, 1 + F**2 // s.l)

    def sqrt(s):
        assert s.l > 0
        return I(isqrt(s.l * F), 1 + isqrt(s.r * F))


def C(a):
    return a if type(a) == J else J(a)


class J:
    def __init__(s, v, d=0, e=0):
        s.v = v
        s.d = d
        s.e = e

    def __neg__(s):
        return J(-s.v, -s.d, -s.e)

    def __add__(s, a):
        a = C(a)
        return J(s.v + a.v, s.d + a.d, s.e + a.e)

    __radd__ = __add__

    def __sub__(s, a):
        return s + (-a)

    def __rsub__(s, a):
        return (-s) + a

    def __mul__(s, a):
        a = C(a)
        return J(
            s.v * a.v, s.d * a.v + s.v * a.d, s.e * a.v + 2 * s.d * a.d + s.v * a.e
        )

    __rmul__ = __mul__

    def inv(s):
        k = s.v.inv()
        return J(k, -s.d * k * k, (2 * s.d * s.d * k - s.e) * k * k)

    def sqrt(s):
        k = s.v.sqrt()
        w = (2 * k).inv()
        d = s.d * w
        return J(k, d, (s.e - 2 * d * d) * w)


def sq(a):
    return a * a


def check(l, r):
    R, S, H = [I(x, y) for x, y in zip(l, r)]
    f = I(F // 2, F // 2)
    p = (R * R - f * f).sqrt()
    ca = p * R.inv()
    sa = ((1 - ca) * f).sqrt()
    ca = ((1 + ca) * f).sqrt()
    W = (1 - H * H).sqrt()
    b = J(sa * W + ca * H, (ca * W - sa * H) * f, -(sa * W + ca * H) * f * f)
    u = J(ca * W - sa * H, -b.v * f, -(ca * W - sa * H) * f * f)
    z = 2 * H * W
    w = 1 - 2 * H * H
    j = b.v * w + u.v * z
    k = u.v * w - b.v * z
    X = (J(S * S) - sq(u * R)).sqrt() - b * R
    x = X * J(j, 3 * k * f, -9 * j * f * f)
    y = X * J(k, -3 * j * f, -9 * k * f * f)
    r2 = sq(x - p) + sq(y + f)
    yb = (r2 - S * S) * f
    xb = -(J(S * S) - sq(yb - f)).sqrt() + p
    q2 = sq(S - f)
    d = (r2 + S * S) * f - q2
    residual = sq(x - xb) + sq(y - yb) + r2 * f + d.inv() * sq(S * S - q2)
    return residual.e.r


def recurse(l, r, n):
    try:
        if check(l, r) < 0:
            return 1
    except AssertionError:
        pass
    assert n < 27, (l, r)
    a = n % 3
    m = (l[a] + r[a]) // 2
    return recurse(l, r[:a] + [m] + r[a + 1 :], n + 1) + recurse(
        l[:a] + [m] + l[a + 1 :], r, n + 1
    )


print(
    recurse(
        [5618 * F // 10000, 750 * F // 1000, 0],
        [5715 * F // 10000, 786 * F // 1000, 8 * F // 100],
        0,
    )
)
