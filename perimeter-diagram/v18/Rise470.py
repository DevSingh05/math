"""Joint and rotated chord probes outside the two-tie patch.

Use python-flint 0.9.0 with assertions enabled.
Angular inputs here are angles in radians.
"""

from flint import arb as A, ctx
from collections import Counter

ctx.prec = 120
pi = A.pi()
zero = A(0)


def setup(t, p):
    # Section 44, on the best full branch.
    x = (1 - 2 * t) / (2 - 2 * t)
    i = x.asin()
    z = (pi - p) / 2
    L = p + z - 2 * i
    a = (p + z - i).sin() * (L.cos() + (p - z).cos())
    k = L.sin() / (L.sin() ** 2 + 2 * x * a).sqrt()
    R = k * (1 - t)
    h = (1 - x).asin()
    a0 = h + 2 * i - (2 * x * (h + i).cos()).asin()
    return k, R, 1 / (2 * a0.sin()), a0, pi / 2 - i, 1 / (2 * x)


def test(t0, t1, p, P, r, U, y, Y):
    # p,P bound the full angle, r,U the competitor angle,
    # and y,Y the displacement theta=q/2.
    a = setup(t0, p)
    b = setup(t1, P)
    P = P.min(b[3])
    if P < p or U < p:
        return "out"
    m = setup(t1, p)
    k = a[0]
    K = b[0]
    R = m[1]
    U = U.min((1 / (2 * R)).asin())
    r = r.max(p)
    if U < r:
        return "out"
    Y = Y.min((3 * U - pi) / 2)
    if Y < y:
        return "out"
    lam = a[2] - R
    z = (pi - U) / 2
    Z = (pi - r) / 2
    pz = (pi - P) / 2
    v = z + y
    V = U.min(Z + Y)
    w = z - Y

    def F(s):
        return s - (k * s.sin()).asin()

    def G(s):
        return (k * s.sin()).asin()

    d = pi / 2 - (F(U) + F(V)) / 2
    D = b[4]
    if not A("1.3") < d or not D < 2 * G(v):
        return "split"
    C = d.sin()

    def single(x):
        return (d / 2).tan() + (G(x) - d / 2).tan()

    val = C * single(v)

    # Use secants of the primitive, with quadrature for short intervals.
    def f(s):
        t = K * s.cos()
        return 1 - t / (1 - (K * s.sin()) ** 2).sqrt()

    def top(x, y):
        length = y - x
        if length > A(".0001"):
            return 1 - ((K * y.sin()).asin() - (K * x.sin()).asin()) / length
        z = (x + y) / 2
        return (f(x) + 2 * f(z) + f(y)) / 4

    def bot(x, y):
        if y - x > A(".0001"):
            return top(x, y)
        z = (x + y) / 2
        return (f((x + z) / 2) + f((z + y) / 2)) / 2

    # At fixed theta shift the center to min(Z,U-theta).
    zh = Z.min(U - y)
    zl = Z.min(U - Y)
    if not 0 < zl - Y or not 0 < z - Y:
        return "split"
    J = bot(zl - Y, zl) / top(zh, (zh + Y).min(U))
    slope = val + 2 * J - 2
    if not slope > 0:
        return "split"
    # The slope handles u=p and the fixed-X path from u<p.
    if U <= p:
        return "base"
    if not U > p:
        return "split"
    near = lam < A(".0035")
    h = A(".25")
    margin = A(".04")
    if near and Y < h * (r - P).max(zero) + margin:
        return "local"
    assert G(r) < d and G(v) < d
    den = top(P.min(U), U)
    H = bot(z, pz) / den
    if not 0 < H < 2:
        return "split"
    cost = 2 * (1 - H) / (1 - H / 2)
    if cost < val:
        return "single"
    div = U - p
    ratio = y / div
    # On near boxes we need only exclude theta >= h*(u-p)+margin.
    if near:
        ratio = ratio.max(h + margin / div)
    M = ratio * bot(z, v) / (den * (1 - H / 2))
    if cost < val + slope * M:
        return "secant"
    # Move the shorter chord probe toward its unshared arc endpoint.
    shift = (D - 2 * G(w)).max(zero)
    if not D + shift < 2 * G(r) or not shift < d:
        return "split"
    eps = (G(r) - (3 * D + 2 * shift) / 4).max(zero)
    base = 2 * (d / 2).sin() / ((d / 2).cos() + (2 * eps).cos())
    if not (d / 2).tan() > base:
        return "split"
    cap = base.min(((d - shift) / 2).tan())
    if not base * C < val:
        return "split"
    B = a[5]
    rate = shift.cos()
    adj = zero
    if not shift.is_zero():
        if not y > 0:
            return "split"
        adj = (1 - rate) / (B * y * bot(z, v))
    Cval = single(r)
    q = base * C
    vv = val / C
    fee = cap * (Cval - vv) / (Cval - base) if Cval > vv else zero
    # Charge the constant rotation cost against eta.
    sa = slope - fee * (C * rate * J + adj)
    if sa > 0 and cost < val + fee * C * rate + sa * M:
        return "weighted" if shift.is_zero() else "swivel"
    if shift.is_zero() and cost < 2 * q:
        if sa > 0 and (cost - val - fee * C) * (1 - J) * (2 - q) < (2 * q - cost) * sa:
            return "mix"
        if (cost - val) * (1 - J) * (2 - q) < (2 * q - cost) * slope:
            return "pair"
    return "split"


def endpoints():
    t0, t1 = A(".453"), A(".47")
    a = setup(t0, pi / 3)
    b = setup(t1, pi / 3)
    x = (1 - 2 * t0) / (2 - 2 * t0)
    assert x < A(".086") and 1 / (2 * x - x * x).sqrt() > 2 / (1 - x * x).sqrt()
    assert (1 - x).asin() + 2 * x.asin() < pi / 2
    assert b[1] > A(".511") and (1 / (2 * b[1])).asin() < A("1.37")
    assert b[3] < A("1.35") and (1 / (2 - 2 * t1)).asin() < A("1.3")
    assert (3 * A("1.37") - pi) / 2 < A(".5")
    assert a[0] > A(".946") and (A("1.35") / 2).cos() > A(".78")
    k, v = A(".946"), A("1.37")
    assert k * v.cos() / (1 - (k * v.sin()) ** 2).sqrt() > A(".5")
    z = A(".511") * A(".78")
    assert 2 * z / (1 - (z / A(".547")) ** 2).sqrt() > A("1.1") > 1 / (1 - x * x).sqrt()


def run():
    endpoints()
    weights = (26, 1, 1, 2)
    th = ".47"
    rows = [
        (A(".453"), A(th)),
        (pi / 3, A("1.35")),
        (pi / 3, A("1.37")),
        (zero, A(".5")),
    ]
    stack = [(0, rows)]
    cnt = Counter()
    depth = 0
    n = 0
    while stack:
        d, row = stack.pop()
        verdict = test(*(x for pair in row for x in pair))
        if verdict != "split":
            cnt[verdict] += 1
            depth = max(depth, d)
            continue
        assert d < 60, (d, row, cnt)
        n += 1
        i = max(range(4), key=lambda j: (row[j][1] - row[j][0]) * weights[j])
        a, b = row[i]
        mid = (a + b) / 2
        stack.extend(
            (d + 1, row[:i] + [pair] + row[i + 1 :]) for pair in [(a, mid), (mid, b)]
        )
    print("Leaves", n + 1, cnt, "depth", depth)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    run()
