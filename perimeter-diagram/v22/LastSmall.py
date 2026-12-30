"""The two smaller-tilt comparisons as the five-arc phase collapses.

Run in the same directory as CapLast.py and AlignedSix.py.
Use python-flint 0.9.0 with assertions enabled.
"""

from CapLast import Cap, low, dsign, test, mapbox, outside, ctx, I, A, J, pi, at

ctx.cap = 3


def shifts(z):
    e, x, t, b = z.e, z.x, z.t, z.b
    B0 = t.cc * t.h + t.sc * t.l
    X = (
        t.sh / (((1 + e * B0) / 2).sqrt() * ((1 + e * t.D) / 2).sqrt())
        + z.d0 * z.ci / t.N
    )
    HOm = (e * (t.dh + z.om)).cos() / t.N
    L = 2 * z.cg * HOm
    z1 = (z.m0 * HOm - X) / L
    sd = t.cc * (z.cq * t.cf - x * z.Q * t.sf) - t.sc * (z.Q * t.cf + z.cq * t.sf)
    cd = t.sc * (z.cq * t.cf - x * z.Q * t.sf) + x * t.cc * (z.Q * t.cf + z.cq * t.sf)
    z2 = -z.V0 / (2 * z.cg * (sd * z.cg + cd * z.sg))
    T = sd / (1 + cd)
    return T, z1, z2, L


def cost(x, T, w):
    B = 2 / (1 + x * T * (T - w))
    return B * B * (T - B * w / 6)


def lowtest(e, v, w):
    e, y, q = mapbox(e, v, w)
    if outside(e, y):
        return "out"
    z = low(Cap(e, y, q))
    if z.m < 0:
        return "post"
    if z.dp > 0 and z.dm > 0:
        return "pos"
    dp, dm = dsign(z)
    if (not z.dp > 0 and not dp < 0) or (not z.dm > 0 and not dm > 0):
        return 1
    if not y > 2:
        return 2
    return "ok"


def find(e, y):
    q = (y - A("1.4")).mid()
    for i in range(4):
        v = low(Cap(e.mid(), y.mid(), J([q, 1])), False).m
        q = (q - v[0] / v[1]).mid()
    return q


def merge(e, y, q):
    z = low(Cap(e, y, J([q, 1])), True)
    dz = z.m[1]
    z.five(False)
    return dz, -z.dp[1], z.F[1], -z.F[1] * z.cq[0]


def enclosure(e, y):
    q = find(e, y)
    box = I(0, A("4.5") / (1 + 9 * e.lower()))
    t = low(Cap(e, y, q), False)
    a = low(Cap(J([e, 1]), y, q), False).m[1]
    b = low(Cap(e, J([y, 1]), q), False).m[1]
    mc = low(Cap(e.mid(), y.mid(), q), False).m
    m = (mc + a * (e - e.mid()) + b * (y - y.mid())).intersection(t.m)
    box = box.intersection(q + A(0, abs(m) / A(".95")))
    for i in range(2):
        r = low(Cap(e, y, J([box, 1])), False).m[1]
        if not r < 0:
            raise ValueError("inverse")
        box = box.intersection(q - m / r)
    if not 0 < q < A("4.5") / (1 + 9 * e.upper()):
        raise ValueError("wide")
    return box


def eq(e, v):
    return (A(32).sqrt() - v) / (1 + 10 * e)


def merger(e, v):
    y = eq(e, v)
    if y < 2:
        return "off"
    if not y > A("1.6"):
        return 0
    q = enclosure(e, y)
    if not 0 < q:
        return 1
    x = e * e
    z = low(Cap(e, y, q))
    if z.dp > 0:
        return "pos"

    def c(z):
        b = (1 - x * z.sn**2).sqrt()
        c = (1 - 4 * x**2 * x * z.sn**2).sqrt()
        return z.sn * (c - 2 * x * b) / (1 + b * c + 2 * x * x * z.sn**2), b / c

    T, r = c(z)
    t, r0 = c(low(Cap(e, y, A(0)), False))
    d = (-z.dp).max(0)
    a = r0 * d
    if not t > a:
        return 2
    A2 = 2 * r0 / (1 + x * t * (t - a))
    if not A2 * a / r0 < 2 * T:
        return 3
    mq, dq, fq, N = merge(e, y, q)
    if not (mq < 0 and N > 0):
        return 4
    h = z.five(False).F
    K = (
        A2
        * (
            (T - A2 * d / 6) / (A(".995") * (1 / (2 * N) + A(".3") * h.max(0) / N**3))
        ).sqrt()
    )
    if h > K * d:
        return "direct"

    def der(l, u):
        w = low(Cap(l, eq(l, u), q))
        qj = -w.m[1] / mq
        df = w.five(False).F[1] + fq * qj
        dd = -w.dp[1] + dq * qj
        return df - K * dd

    if (
        e < A(".003")
        and v < A(".2")
        and der(J([e, 1]), v) > 0
        and der(e, J([v, 1])) > 0
        and e.contains(0)
        and v.contains(0)
    ):
        return "derivative"
    ec = e.mid()
    vc = v.mid()
    yc = eq(ec, vc)
    qc = enclosure(ec, yc)
    Z = low(Cap(ec, yc, qc))
    fc = Z.five(False).F
    dc = -Z.dp
    h0 = fc - K * dc
    if h0 + der(J([e, 1]), v) * (e - ec) + der(e, J([v, 1])) * (v - vc) > 0:
        return "taylor"
    return 5


def root65(e):
    pt, yr, k, l = at(e, 0)
    Y = yr[0]
    if Y * (1 + 10 * e) < A(32).sqrt() * e:
        return "direct"
    if 2 * yr[2] * (1 + 10 * e) + 20 * yr[1] < 0 and e.contains(0):
        return "second"
    E = e.mid()
    yc = at(E, 0, [A("1e-22")] * 2)[1][0]
    if (
        yc * (1 + 10 * E)
        - A(32).sqrt() * E
        + (e - E) * (yr[1] * (1 + 10 * e) + 10 * Y - A(32).sqrt())
        < 0
    ):
        return "mean"
    return 4


def testh(e, Y, Q):
    if Y * (1 + 10 * e) > A(32).sqrt():
        return "out"
    z = Cap(e, Y, Q).five(False)
    if z.S < 0 or z.de < 0 or z.F < 0:
        return "skip"
    if not (
        z.de > 0
        and z.b.M + z.K > 0
        and z.K < 0
        and e * z.delta < A(".5")
        and z.t.sc > A(".6")
        and z.b.sc > A(".6")
        and 0 < pi / 2 - e * z.t.dh - e * z.om < pi
    ):
        return 1
    z = Cap(e, Y, J([Q, 1])).five()
    F = z.F
    T, X, W, L = shifts(z)
    if not (z.d0[0] > 0 and z.Ya[0] - z.xi[0] > 0 and L[0] > 0):
        return 2
    N = -F[1] * z.cq[0]
    if not N > 1:
        return 3
    if not (2 * F[2] * z.cq[0] ** 2 - e**2 * Q * F[1] > A("1.8")):
        return 4
    for i, w in enumerate((X, W)):
        if w[0] < 0:
            continue
        if not w[0] < T[0] or not e * L[0] * w[0] < z.Ya[0] - z.xi[0]:
            return 5
        P = cost(e * e, T, w) * w * w
        h = N - (2 * z.cq[0] ** 2 * P[2] - e * e * Q * P[1])
        if i == 0 and not h > 0:
            return 6
        if i == 1 and not h < 0:
            return 7
    return "ok"


def middle(k):
    return test(
        testh,
        [I(A(".007") * k, A(".007") * (k + 1)), I(2, "5.68"), I(0, "4.8")],
        [42, 3, 1],
    )


def lower():
    print("Domain", test(root65, [I("0", ".084")], [1]), flush=True)
    print(
        "Derivative signs",
        test(lowtest, [I(0, ".084"), I("1.18", "5.68"), I(0, "4.5")], [80, 2, 1]),
        flush=True,
    )
    print(
        "At merger",
        test(merger, [I(0, ".084"), I(0, "3.66")], [32, 1], h=46),
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    lower()
    for k in range(12):
        print("Curvature", k, middle(k), flush=True)
