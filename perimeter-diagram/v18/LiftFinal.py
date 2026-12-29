"""Sweeping a continuous interval of width constraints for two long chords.

Keep this file with Cap.py, Gain.py and Curve.py.

Use python-flint 0.9.0 with assertions enabled.
Angular inputs here are angles in radians.
"""

from Cap import A, J as Jet, ctx, pi, full, start, slope, geometry, solve, box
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
    if not A("1.31") < d or not D < 2 * G(v):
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
    near = lam < A(".003")
    h = A(".25")
    margin = A(".085")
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

    # Section 45 lower comparison in units of X-L.
    lower = (b[2] - setup(t0, P)[1]).max(zero) / (1 - 2 * t0)
    yu = b[5] * (1 - k)
    y0 = a[5] * (1 - setup(t1, b[3])[0])
    profit = (A(".248") - yu).max(zero) * lower
    c0 = A(".95")
    profit *= c0 / (A(".248") - y0)
    xh = b[5] * (2 * D - pi + F(U) + F(V))
    if not xh > 0:
        return "split"
    assert y0 < A(".248")
    gain = profit / xh

    def sweep():
        # common lower aperture d and left/right residuals
        amax = pi / 2 - ((r - (K * r.sin()).asin()) + (v - (K * v.sin()).asin())) / 2
        ca = 2 * G(r) - amax
        cb = 2 * G(v) - amax
        if not (0 < cb and 0 < ca < d):
            return "split"
        # lower bound S on X-L
        gmin = bot(p, r)
        delta_p = (r - P).max(zero)
        delta_cost = (delta_p * gmin) / 2
        if r > P:
            ZA = (pi - P) / 2
            delta_cost = delta_cost.max(
                r
                - (K * r.sin()).asin()
                + Z
                - (K * Z.sin()).asin()
                - P
                + (K * P.sin()).asin()
                - ZA
                + (K * ZA.sin()).asin()
            )
        S = a[5] * (y * bot(z, v) + delta_cost)
        if near:
            S = S.max(a[5] * ((h * delta_p + margin) * bot(z, v) + delta_cost))
        if not S > 0:
            return "split"
        # pay all errors via S. Rotation Y relative X
        delta = (D - 2 * G(w)).max(A(".09"))
        shiftmin = d + pi / 2 - (F(U) + F(Z - y)) / 2 - 2 * (K * U.sin()).asin() + delta
        shiftmax = (
            amax
            + pi / 2
            - (r - (K * r.sin()).asin() + w - (K * w.sin()).asin()) / 2
            - 2 * G(r)
            + delta
        )
        can = shiftmin > 0 and shiftmax < d and delta < d
        sine = d.sin()
        for l0, r0 in [
            (".85", ".13"),
            (".7", ".14"),
            (".8", ".12"),
            (".4", ".12"),
            (".6", ".145"),
            (".3", ".15"),
            (".2", ".09"),
            (".65", ".10"),
            (".9", ".105"),
            (".4", ".30"),
            (".8", ".30"),
            ("0", ".12"),
            ("0", ".0"),
        ]:
            ll = cb * A(l0)
            rr = A(r0).min(ca)
            mb = ((cb - ll) / 2).tan()
            ma = ((ca - rr) / 2).tan()

            # angular impulse
            def H(c, x):
                return (
                    2
                    * ((d - c) / 2).sin()
                    * ((d - x) / 2).sin()
                    / (sine * ((c - x) / 2).cos())
                )

            hl = H(cb, ll)
            hr = H(ca, rr)
            hh = hl.min(hr)
            EX = (ll.sin() + rr.sin() + mb * ll.cos() + ma * rr.cos() + hh) * C - (
                ll
                - ll.sin()
                + rr
                - rr.sin()
                + mb * (1 - ll.cos())
                + ma * (1 - rr.cos())
            ) / S
            EX += gain
            B0 = EX + 2 * J - 2
            if B0 > 0 and cost < EX + M * B0:
                return "sweep"
            if not can or not hl > hr:
                continue
            x = (shiftmax - ll).max(zero)
            z0 = (shiftmin - ll).max(zero)
            if not hh * shiftmin.sin() + mb * z0.sin() > 1 - x.cos():
                continue
            W = ((hl - hr) * sine / (d - shiftmin).sin()).min(((d - delta) / 2).tan())
            Q0 = C * delta.cos()
            rate = (1 - delta.cos()) / S
            b0 = B0 - W * (Q0 * J + rate)
            A0 = EX + W * (Q0 - rate)
            if b0 > 0 and cost < A0 + M * b0:
                return "both"
        return "split"

    # Move the shorter chord probe toward its unshared arc endpoint.
    shift = (D - 2 * G(w)).max(zero)
    if not D + shift < 2 * G(r) or not shift < d:
        return sweep()
    eps = (G(r) - (3 * D + 2 * shift) / 4).max(zero)
    base = 2 * (d / 2).sin() / ((d / 2).cos() + (2 * eps).cos())
    if not (d / 2).tan() > base:
        return sweep()
    cap = base.min(((d - shift) / 2).tan())
    if not base * C < val:
        return sweep()
    B = a[5]
    rate = shift.cos()
    adj = zero
    if not shift.is_zero():
        if not y > 0:
            return sweep()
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
    return sweep()


def height():
    # Extra gain over the best full model at y = .248.
    y = A(".248")
    for j in range(512):
        e = box(".186", ".197", j, 512)
        p0 = A("1.25")
        assert full(e, start(e))[0] < y
        for _ in range(6):
            Y = full(e.mid(), Jet([p0, 1]))[0]
            p0 = (p0 - (Y[0] - y) / Y[1]).mid()
        assert pi / 3 < p0 < start(e)
        err = full(e, p0)[0] - y
        p = p0.union(p0 - err / A("-2").union(A("-.1")))
        for _ in range(2):
            assert pi / 3 < p < start(e)
            p = p0.union(p0 - err / full(e, Jet([p, 1]))[0][1])
        q0 = solve(e, y)
        err = geometry(e, y, q0, 0)[0]
        Q = A("-.11").union(A(".28"))
        assert A("-.11") < q0 < A(".28")
        for _ in range(2):
            Q = q0.union(q0 - err / geometry(e, y, Q, 0)[1])
            assert A("-.11") < Q < A(".28")

        def gain(e, p, q):
            return geometry(e, y, q, 3) - full(e, p)[1]

        val = gain(e.mid(), p0, q0)
        for i, d in enumerate([e - e.mid(), p - p0, Q - q0]):
            args = [e, p, Q]
            args[i] = Jet([args[i], 1])
            val += d * gain(*args)[1]
        assert val > 0


def endpoints():
    t0, t1 = A(".48"), A(".482")
    a = setup(t0, pi / 3)
    b = setup(t1, pi / 3)
    x = (1 - 2 * t0) / (2 - 2 * t0)
    assert x < A(".086") and 1 / (2 * x - x * x).sqrt() > 2 / (1 - x * x).sqrt()
    assert (1 - x).asin() + 2 * x.asin() < pi / 2
    assert b[1] > A(".507") and (1 / (2 * b[1])).asin() < A("1.408")
    assert b[3] < A("1.385") and (1 / (2 - 2 * t1)).asin() < A("1.31")
    assert (3 * A("1.408") - pi) / 2 < A(".55")
    assert a[0] > A(".976") and (A("1.385") / 2).cos() > A(".769")
    k, v = A(".976"), A("1.408")
    assert k * v.cos() / (1 - (k * v.sin()) ** 2).sqrt() > A(".5")
    z = A(".507") * A(".769")
    assert 2 * z / (1 - (z / A(".52")) ** 2).sqrt() > A("1.1") > 1 / (1 - x * x).sqrt()
    for t in [t0, t1]:
        e = ((1 - 2 * t) / (2 - 2 * t)).sqrt()
        assert A(".186") < e < A(".197")
    assert slope(x.sqrt()) > A(".95")
    t = A(".48")
    assert slope(((1 - 2 * t) / (2 - 2 * t)).sqrt()) > A(".95")


def run():
    endpoints()
    height()
    print("Endpoint and gain tests passed")
    weights = (30, 1, 1, 2)
    windows = [
        (A(".48"), A(".482")),
        (pi / 3, A("1.385")),
        (pi / 3, A("1.408")),
        (zero, A(".55")),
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
