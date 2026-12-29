"""Exact radical certificate for a two-chord comparison in the perimeter diagram."""

from functools import lru_cache
from math import isqrt

S = 10**28


class I:
    """Closed interval with endpoints scaled by S."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi
        assert self.lo <= self.hi

    def __add__(self, other):
        a = num(other)
        return I(self.lo + a.lo, self.hi + a.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-num(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        a = num(other)
        if min(self.lo, a.lo) >= 0:
            return I(self.lo * a.lo // S, -(-self.hi * a.hi // S))
        p = [x * y for x in (self.lo, self.hi) for y in (a.lo, a.hi)]
        return I(min(p) // S, -(-max(p) // S))

    __rmul__ = __mul__

    def __truediv__(self, other):
        a = num(other)
        assert a.lo > 0 and self.lo >= 0
        return I(self.lo * S // a.hi, -(-self.hi * S // a.lo))

    def __rtruediv__(self, other):
        return num(other) / self

    def __lt__(self, other):
        return self.hi < num(other).lo


def num(x):
    return x if isinstance(x, I) else I(x * S)


def low(a, b):
    return I(min(a.lo, b.lo), min(a.hi, b.hi))


def high(a, b):
    return I(max(a.lo, b.lo), max(a.hi, b.hi))


def root(x):
    a = num(x)
    assert a.lo >= 0
    return I(isqrt(a.lo * S), isqrt(a.hi * S) + 1)


# Acute angles are represented by their sines throughout.
def C(x):
    return root(1 - x * x)


def half(x):
    return root((1 + C(x)) / 2)  # (pi-x)/2


def mid(x, y):
    return root((1 - C(x) * C(y) + x * y) / 2)


def sub(x, y):
    return x * C(y) - C(x) * y


def add(x, y):
    return x * C(y) + C(x) * y


def tanhalf(x):
    return x / (1 + C(x))


e = root(3) / 2  # pi/3
b = 1 / root(3)
onehalf = num(1) / 2


@lru_cache(None)
def params(t0):
    t = I(t0)
    s = 1 - t
    beta, i = 1 / (2 * s), (onehalf - t) / s
    rho = root(num(3) / 4 - t) - (onehalf - t) * b
    end = 1 / (2 * add(beta, i))
    return beta, i, rho, end


def Q(k, i, x):
    # f(L-ell(x)) with sin(iota)=i
    d = sub(add(i, i), sub(x, k * x))
    y = C(d) - k
    assert d.lo > 0 and y.lo > 0
    return d / root(d * d + y * y)


def test(t0, t1, r0, r1):
    B, i, _, end = params(t0)
    B1, j, rho, _ = params(t1)
    r = I(max(r0, rho.lo))
    R = I(min(r1, end.hi))
    if R < r:
        return "outside"
    # E is decreasing. The separate terminal estimate covers this box.
    if t0 >= 41 * S // 100 and end.hi - r.lo <= S // 1000:
        return "terminal"
    a, amin = 1 / (2 * r), 1 / (2 * R)
    z, m = half(a), add(a, a)
    k, h = 2 * r * B, 2 * R * B1

    # The same upper k is used in all slope ratios.
    def K(x):
        return 1 - h * C(x) / C(h * x)

    def upper(x, y):
        return (K(x) + 2 * K(mid(x, y)) + K(y)) / 4

    def lower(x, y):
        q = mid(x, y)
        return (K(mid(x, q)) + K(mid(q, y))) / 2

    # Composite trapezoid and midpoint means on four equal pieces.
    def top(x, y):
        c = mid(x, y)
        return (upper(x, c) + upper(c, y)) / 2

    def bottom(x, y):
        c = mid(x, y)
        return (lower(x, c) + lower(c, y)) / 2

    if not K(e) + K(a) < 3 * K(mid(z, e)):
        return "split"
    w = e * C(a) + a / 2  # 2pi/3-a
    if not 1 - j < 2 * k * w * k * w:
        return "split"
    # Bracket the model angles by the monotone fixed-point iteration.
    u, U = e, a
    for _ in range(6):
        u = low(amin, high(e, Q(k, i, half(u))))
        U = low(a, high(e, Q(h, j, half(U))))
    # g and G bound h from below and above. V is an upper bound
    # for the second model angle and W a lower bound for the third.
    g = high(z, Q(k, i, a))
    G = low(a, high(half(amin), Q(h, j, amin)))
    V = low(a, high(half(u), G))
    W = high(m, add(U, V))
    if half(amin) < g:
        p = num(0)
    elif V < u:
        y = sub(a, u)
        p = y / (y + sub(a, V))
    else:
        p = onehalf
    # At the symmetric endpoint, compare the exact secant cost
    # to the one-chord coefficient D.
    J = bottom(m, W) / (p * top(U, a) + (1 - p) * top(V, a))
    F = C(a) * C(B) + a * B
    d0 = F / (1 + sub(a, B))
    y = k * g
    ta = y / C(y)
    D = (d0 + (ta - d0) / (1 + ta * d0)) * F
    if not 2 * (1 - J) < D:
        return "split"
    if half(amin) < g:
        return "simple"
    # Two chords near the equal pair of smaller angles.
    H = bottom(z, half(U)) / top(U, a)
    if not 2 * K(a) < 5 * K(z):
        return "split"
    vb = low(e, add(half(u), sub(a, u)))
    wb = high(w, sub(z, sub(a, u)))
    cost = 2 * (1 - H) / (2 - H) * 2 + 1 - 2 * K(mid(z, wb)) / (K(half(u)) + K(vb))
    s = add(B, B)
    # sin(2 beta + iota - pi/2), using cos(2 beta)=1-2B^2
    v = s * j - (1 - 2 * B * B) * C(j)
    D2 = (C(a) / a + tanhalf(v)) * F
    D3 = 2 * tanhalf(k * w) * F
    if cost < 3 * D / 2 and cost < 2 * D2 and cost < 2 * D3:
        return "pair"
    return "split"


def verify(t0, t1, r0, r1, depth=0):
    global max_depth
    result = test(t0, t1, r0, r1)
    if result != "split":
        counts[result] += 1
        max_depth = max(max_depth, depth)
        return
    assert depth < 28, (t0, t1, r0, r1)
    if t1 - t0 > 4 * (r1 - r0):
        T = (t0 + t1) // 2
        verify(t0, T, r0, r1, depth + 1)
        verify(T, t1, r0, r1, depth + 1)
    else:
        R = (r0 + r1) // 2
        verify(t0, t1, r0, R, depth + 1)
        verify(t0, t1, R, r1, depth + 1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = dict(outside=0, simple=0, pair=0, terminal=0)
    max_depth = 0
    assert params(S * 4232 // 10000)[2].lo > S * 527 // 1000
    assert params(S * 34 // 100)[3].hi < S * 56 // 100
    verify(S * 34 // 100, S * 4232 // 10000, S * 527 // 1000, S * 56 // 100)
    assert counts == dict(outside=6, simple=89, pair=202, terminal=16)
    assert max_depth == 16
    print(counts, "depth", max_depth)
