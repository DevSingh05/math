"""Sign tests at the two ends of the one-unit-chord family.

All intervals enclose their endpoints in units of 10^(-15).
Run with Python 3.10 or newer, with assertions enabled.
"""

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


def sq(x):
    return x * x


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def norm2(a):
    return sq(a[0]) + sq(a[1])


def check(l, r):
    # R is the circumradius and S is one minus the erosion depth.
    R, S = [I(x, y) for x, y in zip(l, r)]
    f = I(F // 2, F // 2)
    p = (R * R - f * f).sqrt()
    ca = p * R.inv()
    a = ((1 - ca) * f).sqrt()
    c = ((1 + ca) * f).sqrt()
    H = c * (1 - 2 * ca) if endpoint else I(0, 0)
    W = (1 - H * H).sqrt()
    b = a * W + c * H
    u = c * W - a * H
    z = 2 * H * W
    w = 1 - 2 * H * H
    X = (S * S - sq(u * R)).sqrt() - b * R
    x = X * (b * w + u * z)
    y = X * (u * w - b * z)
    A = x, y
    X3 = X * (b * w - u * z), -X * (u * w + b * z)
    V1 = -R * w, R * z
    V2 = p, f
    V3 = p, -f
    T = X * (f * b + p * u)
    v = -2 * z * T
    r2 = S * S + 2 * v
    l = (S * S - sq(v - f)).sqrt()
    u = p - l
    B = u, v
    q2 = sq(S - f)
    d = S * S + v - q2
    G = sq(x - u) + sq(y - v) - 4 * q2 + sq(v) * d.inv()
    assert G.l > 0


def recurse(l, r, n):
    try:
        check(l, r)
        return 1
    except AssertionError:
        if n >= 42:
            print(l, r)
            raise
    a = n % 2
    m = (l[a] + r[a]) // 2
    return recurse(l, r[:a] + [m] + r[a + 1 :], n + 1) + recurse(
        l[:a] + [m] + l[a + 1 :], r, n + 1
    )


if not __debug__:
    raise ValueError("Run without optimization.")

for endpoint, upper in [(False, 5673), (True, 5678)]:
    print(
        endpoint,
        upper,
        recurse(
            [5646 * F // 10000, 764 * F // 1000],
            [upper * F // 10000, 780 * F // 1000],
            0,
        ),
    )
