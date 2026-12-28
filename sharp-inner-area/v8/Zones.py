"""Additional contact-shape intervals at optimal Cheeger depth.

All intervals enclose their endpoints in units of 10^(-15).
Run with Python 3.10 or newer, with assertions enabled.
"""

from math import isqrt

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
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


def residual(l, r, kind):
    R, S = [I(x, y) for x, y in zip(l[:2], r[:2])]
    f = I(F // 2, F // 2)
    p = (R * R - f * f).sqrt()
    ca = p * R.inv()
    a = ((1 - ca) * f).sqrt()
    c = ((1 + ca) * f).sqrt()
    Hmax = c * (1 - 2 * ca)
    H = Hmax if kind == 1 else I(0, 0)
    if kind == 2:
        if l[2] > Hmax.r:
            return True
        H = I(l[2], min(r[2], Hmax.r))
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
    return -G.r > 0 if kind == 2 or kind == -1 else G.l > 0


def verify(kind, left, right, tmin, tmax):
    # Inputs are scaled by 100000.
    a = [left, 100000 - tmax]
    b = [right, 100000 - tmin]
    if kind == 2:
        a.append(0)
        b.append(8000)
    lo = [x * (F // 100000) for x in a]
    hi = [x * (F // 100000) for x in b]
    todo = [(lo, hi, 0)]
    count = 0
    while todo:
        l, r, n = todo.pop()
        try:
            if residual(l, r, kind):
                count += 1
                continue
        except AssertionError:
            pass
        assert n < 64, (l, r, kind)
        j = max(range(len(l)), key=lambda i: (r[i] - l[i]) * (4, 1, 1)[i])
        x = (l[j] + r[j]) // 2
        assert l[j] < x < r[j]
        todo.append((l, r[:j] + [x] + r[j + 1 :], n + 1))
        todo.append((l[:j] + [x] + l[j + 1 :], r, n + 1))
    print(kind, left, right, tmin, tmax, count, flush=True)


if __name__ == "__main__":
    verify(0, 56730, 56760, 22000, 23340)
    verify(1, 56780, 56820, 22000, 23310)
    verify(-1, 56770, 56785, 23290, 23600)
    verify(-1, 56785, 56820, 23273, 23600)
    verify(2, 56830, 56840, 23262, 23600)
    verify(2, 56840, 56860, 23250, 23600)
    verify(2, 56860, 57150, 23109, 23600)
    verify(0, 56180, 56460, 22000, 25000)
    verify(1, 56180, 56460, 22000, 25000)
