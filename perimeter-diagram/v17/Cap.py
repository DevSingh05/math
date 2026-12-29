"""Four-arc merger at the one-unit cap.
Use python-flint 0.9.0 with assertions enabled, alongside Gain.py and Curve.py.
"""

from Gain import A, J, ctx, pi, full, start, slope

ctx.prec = 112
ctx.cap = 3
# e endpoints, full-angle upper bound, y endpoints, third derivative threshold.
data = [
    (".0837", ".135", "1.466", ".096", ".296", 35),
    (".135", ".17", "1.412", ".144", ".298", 60),
    (".17", ".22", "1.378", ".171", ".303", 100),
    (".22", ".26", "1.332", ".205", ".308", 165),
    (".26", ".29321", "1.298", ".228", ".312", 230),
]


def geometry(e, y, q, mode=1):
    x = e * e
    k = 1 - 2 * x * y
    s = (1 - x) / k
    c = e * ((1 - 2 * y) * (1 - x + k)).sqrt() / k
    tau = c.asin()
    z = (pi / 2 + tau) / 2
    v, w = z + q / 2, z - q / 2

    def g(t):
        h = t.sin()
        j = t.cos()
        d = (1 - (k * h) ** 2).sqrt()
        A = 2 * y * (1 - x * y) / (d + k * j)
        return (2 * x * A * h).asin(), A / d, h / d

    a, m, n = g(v)
    b, j, l = g(w)
    i = x.asin()
    alpha = a - tau
    avg = (a + b) / 2
    ch = (avg.sin() / (2 * x)).asin()
    phi = q + tau + i - ch - (3 * a - b) / 2
    cy = avg.cos() / ch.cos()
    rate = s / (k * c)
    Fq = 1 - cy * (m - j) / 4 - x * (3 * m + j) / 2
    if mode == 0:
        return phi, Fq
    if mode == 3:
        cd = 2 * (-(alpha / 2).sin() * (1 - x).sqrt() / e).asin()
        D = (-alpha.sin() / (1 - 2 * x + 2 * (alpha / 2).sin() ** 2)).atan() + (
            2 * x * cd.sin() / (1 - 2 * x * cd.cos())
        ).atan()
        C = D + cd
        length = (x * C.sin() / ((D - alpha) / 2).cos()).asin() / x
        return length + (b + i) / x + pi / 2 + alpha - i - C
    ay = n - x * m * rate
    by = l - x * j * rate
    Fy = -2 * x * rate - cy * (ay + by) / 2 - x * (3 * ay - by)
    qy = -Fy / Fq
    if mode == 1:
        return qy
    Cd = 2 * (-(alpha / 2).sin() * (1 - x).sqrt() / e).asin()
    D = (-alpha.sin() / (1 - 2 * x + 2 * (alpha / 2).sin() ** 2)).atan() + (
        2 * x * Cd.sin() / (1 - 2 * x * Cd.cos())
    ).atan()
    h = D - alpha
    W = 2 * (h / 2).sin() ** 2 + (Cd / 2).tan() * h.sin()
    py = (2 * x + W) * (ay + m * qy / 2 + rate) + 2 * by - j * qy
    return py


def solve(e, y):
    q = A(".1")
    for i in range(5):
        f, t = geometry(e.mid(), y.mid(), q, 0)
        q = (q - f / t).mid()
    return q


def trend(e, y, q):
    a = geometry(e, y, q)
    Y = J([y, 1])
    b = geometry(e, Y, J([q, a]))[1] / 2
    return geometry(e, Y, J([q, a, b]), 2)


def box(a, b, i, n):
    x = A(a) + (A(b) - A(a)) * i / n
    return x.union(x + (A(b) - A(a)) / n)


def special(E):
    e0, e1, p1, y0, y1, L = E
    for i in range(128):
        e = box(e0, e1, i, 128)
        a = start(e)
        x = e * e
        y = full(e, a)[0]
        end = full(e, pi / 3)[0]
        assert A("1.26") < a < A(p1) and A(y0) < y < A(".256") < end < A(y1), (
            e,
            a,
            y,
            end,
            E,
        )
        for j in range(5):
            t = box(y0, y1, j, 5)
            z = (
                e * ((1 - 2 * t) * (2 - x - 2 * x * t)).sqrt() / (1 - 2 * x * t)
            ).asin()
            assert 2 * x.asin() < z and z + 2 * x.asin() < A(".53") and z < A(".33"), (
                e,
                z,
            )
            for f in range(6):
                q = box("-.53", ".53", f, 6)
                assert geometry(e, t, q, 0)[1] > A(".10"), (
                    e,
                    t,
                    q,
                    geometry(e, t, q, 0)[1],
                )


def fulltest(e, p, L):
    y, P = full(e, J([p, 1]))
    if not -2 < y[1] < -A(".1"):
        return False
    a = P[1] / y[1]
    b = (P[2] - a * y[2]) / y[1] ** 2
    c = (P[3] - a * y[3] - 2 * b * y[1] * y[2]) / y[1] ** 3
    return 2 * b > (15 if L >= 165 else 5) and 6 * c > L


def cuttest(e, y, L):
    q = solve(e, y)
    if not -A(".11") < q < A(".28"):
        return False
    Q = A("-.11").union(A(".28"))
    f0 = geometry(e, y, q, 0)[0]
    d = geometry(e, y, Q, 0)[1]
    if not d > A(".2"):
        return False
    q = q - f0 / d
    if not -A(".11") < q < A(".28"):
        return False
    try:
        w = trend(e, y, q)
    except (ValueError, ZeroDivisionError):
        return False
    return (
        w[1] < (-13 if L >= 165 else -7)
        and 2 * w[2] < L
        and 0 < geometry(e, y, q) < A("2.6")
    )


def cover(f, e, p, L, w=1, d=0, start=9):
    if d >= start and f(e, p, L):
        return 1, d
    if d >= 25:
        raise ValueError((f, e, p, L, w, d))
    if e.rad() * w > p.rad():
        m = e.mid()
        l = cover(f, e.lower().union(m), p, L, w, d + 1, start)
        r = cover(f, m.union(e.upper()), p, L, w, d + 1, start)
    else:
        m = p.mid()
        l = cover(f, e, p.lower().union(m), L, w, d + 1, start)
        r = cover(f, e, m.union(p.upper()), L, w, d + 1, start)
    return l[0] + r[0], max(l[1], r[1])


def endpoint(e):
    y = A(".256")
    p0 = A("1.21")
    for _ in range(5):
        Y = full(e.mid(), J([p0, 1]))[0]
        p0 = (p0 - (Y[0] - y) / Y[1]).mid()
    assert pi / 3 < p0 < start(e)
    err = full(e, p0)[0] - y
    p = p0.union(p0 - err / A("-.1").union(A("-2")))
    for _ in range(2):
        p = p0.union(p0 - err / full(e, J([p, 1]))[0][1])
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
        args[i] = J([args[i], 1])
        h += fun(*args)[1] * dx
    yp, P = full(e, J([p, 1]))
    s = P[1] / yp[1] - geometry(e, y, Q, 2)
    return h, s


def verify():
    for row, m in zip(data, ["2", "1.7", "1.1", ".7", ".30"], strict=True):
        special(row)
        e0, e1, p1, y0, y1, L = row
        e = A(e0).union(A(e1))
        p = (pi / 3).union(A(p1))
        y = A(y0).union(A(y1))
        print(e0, e1, "full", cover(fulltest, e, p, L, 4))
        print(e0, e1, "cut", cover(cuttest, e, y, L, 2))
        for i in range(512):
            h, s = endpoint(box(e0, e1, i, 512))
            assert h < 0 and s > A(m)
    print("Endpoint checks passed")
    t = A(".47")
    assert slope(((1 - 2 * t) / (2 - 2 * t)).sqrt()) < A(".58")
    t = A(".46")
    assert slope(((1 - 2 * t) / (2 - 2 * t)).sqrt()) < A(".23")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verify()
