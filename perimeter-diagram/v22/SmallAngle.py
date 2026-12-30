"""Smaller half-gaps on the full side of the first transition.

Keep this file with Cap.py, Gain.py and Curve.py.

Use python-flint 0.9.0 with assertions enabled.
Angular inputs here are angles in radians.
"""

from Cap import A, J as Jet, ctx, pi, full, start, geometry, solve, box
from collections import Counter

ctx.prec = 120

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
    # Both upper endpoints are below the angle at the one-unit radius.
    if P < p or U < p:
        return "out"
    k = a[0]
    K = b[0]
    r = r.max(p)
    if U < r:
        return "out"
    Y = Y.min((3 * U - pi) / 2)
    if Y < y:
        return "out"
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
    if not A("1.46") < d or not D < 2 * G(v):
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


def endpoint(e):
    y = A(".2495")
    assert full(e, pi / 3)[0] > y and full(e, start(e))[0] < y
    # The positive sign at .22 bounds the merger tilt throughout this band.
    assert geometry(e, A(".256"), A(".22"), 0)[0] > 0
    p0 = A("1.21")
    for _ in range(5):
        Y = full(e.mid(), Jet([p0, 1]))[0]
        p0 = (p0 - (Y[0] - y) / Y[1]).mid()
    assert pi / 3 < p0 < start(e)
    err = full(e, p0)[0] - y
    p = p0.union(p0 - err / A("-.1").union(A("-2")))
    for _ in range(2):
        assert pi / 3 < p < start(e)
        p = p0.union(p0 - err / full(e, Jet([p, 1]))[0][1])
    q0 = solve(e, y)
    res = geometry(e, y, q0, 0)[0]
    Q = A("-.11").union(A(".28"))
    assert -A(".11") < q0 < A(".28")
    for _ in range(2):
        Q = q0.union(q0 - res / geometry(e, y, Q, 0)[1])
        assert -A(".11") < Q < A(".28")

    def fun(e, p, q):
        return geometry(e, y, q, 3) - full(e, p)[1]

    h = fun(e.mid(), p0, q0)
    for i, dx in enumerate([e - e.mid(), p - p0, Q - q0]):
        args = [e, p, Q]
        args[i] = Jet([args[i], 1])
        h += fun(*args)[1] * dx
    assert h > 0
    assert pi / 3 < p < start(e)
    yp, P = full(e, Jet([p, 1]))
    assert P[0] - y * P[1] / yp[1] < A("1.539")
    assert full(e, A("1.226"))[0] < y


def endpoints():
    assert (3 * A("1.283") - pi) / 2 < A(".36")
    assert setup(A(".482"), pi / 3)[0] > A(".97")
    assert (1 / (2 - 2 * A(".49648"))).asin() < A("1.46")
    assert start(A(".187")) > A("1.283")
    k = A(".97")
    r = A("1.283")
    assert k * r.cos() / (1 - (k * r.sin()) ** 2).sqrt() > A(".5")
    for t in [A(".482"), A(".496471981302756540772351 +/- 1.01e-24")]:
        e = ((1 - 2 * t) / (2 - 2 * t)).sqrt()
        assert A(".0837") < e < A(".1865")
    assert pi / 2 - A("1.283") < A(".288")
    for lo, hi in [
        (".0837", ".16"),
        (".16", ".18"),
        (".18", ".185"),
        (".185", ".1865"),
    ]:
        for i in range(1024):
            endpoint(box(lo, hi, i, 1024))


def run():

    endpoints()
    print("Endpoint tests passed")
    weights = (30, 1, 1, 2)
    windows = [
        (A(".482"), A(".49648")),
        (pi / 3, A("1.226")),
        (pi / 3, A("1.283")),
        (zero, A(".36")),
    ]
    stack = [(0, windows)]
    cnt = Counter()
    depth = 0
    while stack:
        d, row = stack.pop()
        verdict = test(*(x for pair in row for x in pair))
        if verdict != "split":
            cnt[verdict] += 1
            depth = max(depth, d)
            continue
        assert d < 60, (d, row, cnt)
        i = max(range(4), key=lambda j: float(row[j][1] - row[j][0]) * weights[j])
        a, b = row[i]
        mid = (a + b) / 2
        stack.extend(
            (d + 1, row[:i] + [pair] + row[i + 1 :]) for pair in [(a, mid), (mid, b)]
        )
    print("Leaves", sum(cnt.values()), cnt, "depth", depth)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    run()
