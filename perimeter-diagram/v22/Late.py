"""Upper comparison above each moving merger when its tilt derivative is nonpositive.

Use python-flint 0.9.0 with assertions enabled. Independent of external data.
"""

from flint import arb as A, arb_series as J, ctx
from collections import Counter

ctx.prec = 112
ctx.cap = 4
pi = A.pi()


def hull(a, b):
    return A(a).union(A(b))


def merger(e, y, tau, q):
    x = e * e

    def side(v):
        k = 1 - 2 * x * y
        H = (1 - (k * v.sin()) ** 2).sqrt()
        l = 2 * y * (1 - x * y) / (H + k * v.cos())
        return (2 * x * l * v.sin()).asin(), l / H

    v = (pi / 2 + tau + q) / 2
    f, K = side(v)
    g, N = side(v - q)
    avg = (f + g) / 2
    chi = (avg.sin() / (2 * x)).asin()
    F = q + tau + x.asin() - chi - (3 * f - g) / 2
    Fq = 1 - avg.cos() / chi.cos() * (K - N) / 4 - x * (3 * K + N) / 2
    return F, Fq


def shrink(e, y, tau):
    Q = hull("0", ".22")
    a, b, c = e.mid(), y.mid(), tau.mid()
    q = A(".1")
    for j in range(4):
        f, h = merger(a, b, c, q)
        q = (q - f / h).mid()
    q = q.min(A(".22")).max(A(0))
    F, _ = merger(e, y, tau, q)
    for j in range(2):
        _, d = merger(e, y, tau, Q)
        if not d > A(".1"):
            return Q
        w = q - F / d
        if not w.overlaps(Q):
            return None
        Q = Q.intersection(w).union(q)
    return Q.intersection(w)


class Angles:
    def support(self, offset):
        v = (offset / 2).sin()
        return self.y + 2 * self.T * v * v

    def cost(self, r):
        G = (r / 2).tan()
        v = r + self.gamma
        m = 2 * (self.gamma.sin() + G * self.gamma.cos())
        xi = self.X - m * (self.L + v).sin() / self.L.sin()
        return (
            -2 * r
            + (2 + self.SE + self.S) * G
            - self.SH * m * v.sin() / self.L.sin()
            + xi * (self.S * (1 + self.Y * G) / (1 - self.Y * G) - 1)
        )

    def guard(self, r):
        G = (r / 2).tan()
        w = self.L + r + self.gamma
        m = 2 * (self.gamma.sin() + G * self.gamma.cos())
        return self.gamma.cos() * (1 + G * G) * w.sin() + m * w.cos()


def shape(e, y, tau, q):
    x = e * e
    B = 1 / (2 * x)
    k = 1 - 2 * x * y
    U = k * tau.cos()
    i = x.asin()

    def side(r):
        H = (1 - (k * r.sin()) ** 2).sqrt()
        ds = 2 * y * (1 - x * y) * r.sin() / (H + k * r.cos())
        f = (2 * x * ds).asin()
        a = f - tau
        cm = x + 2 * U * (y * tau.cos() + ds / (f / 2).cos() * (tau - f / 2).sin())
        diff = cm.acos()
        d = (-a.sin() / (2 * U - a.cos())).atan() + (
            2 * x * diff.sin() / (1 - 2 * x * cm)
        ).atan()
        c = d + diff
        return f, a, c, d, diff

    v = (pi / 2 + tau + q) / 2
    w = v - q
    fp, ap, cp, dp, jp = side(v)
    f, b, cm, dm, j = side(w)
    g = (f + fp) / 2
    chi = (B * g.sin()).asin()
    Delta = chi - g
    J = cp - pi / 2
    K = ap - i
    M = pi / 2 - cm
    L = j
    D = pi / 2 - b
    A0 = ap - pi / 2
    H = pi / 2 - dm
    C = dp - pi / 2
    d = (
        2
        * ((J - A0) / 2).sin()
        * ((C - A0) / 2).sin()
        / ((J - C) / 2).cos()
        / (K - A0).sin()
    )

    def support(z):
        return y + k / x * (z / 2).sin() ** 2

    S = support(f)
    SE = support(fp)
    offset = 2 * (x * cp.sin() / ((dp - ap) / 2).cos()).asin() - fp
    SC = support(offset)
    SH = support(2 * i - fp)
    T = (L / 2).tan()
    jj = T - d * i.cos() / L.sin()
    b0 = cm - b
    X = (b0 / 2).tan() - jj
    s = Angles()
    s.A = A0
    s.H = H
    s.C = C
    s.D = D
    s.J = J
    s.K = K
    s.M = M
    s.X = X
    s.SA = SE
    s.SH = SH
    s.SE = SE
    s.SC = SC
    s.S = S
    s.L = L
    s.d = d
    s.j = jj
    s.delta = Delta
    s.gamma = g
    s.u = pi / 2 - tau
    s.B = B
    s.T = k * B
    s.y = y
    s.Y = (b0 / 2).tan()
    s.last = 3 * s.u - pi + f
    s.f = f
    return s


def Ftest(v, dk, dm, prev):
    a = v.L
    b = v.D - v.M
    J = v.J
    K = v.K
    M = v.M
    r = prev + dm
    A = K - v.A
    dz = (dk / 2).sin() / (((J - v.C) / 2).cos() * ((J - v.C - dk) / 2).cos())
    dd = dz * (v.C - v.A).sin() / A.sin()
    d1 = v.d - dd
    dt = (dm / 2).sin() / ((a / 2).cos() * ((a + dm) / 2).cos())
    dy = (dm / 2).sin() / ((b / 2).cos() * ((b + dm) / 2).cos())
    ds = (v.H - K).sin()
    j2 = (a + dm).sin()
    dj = -dt - ds * (
        dd / a.sin() + d1 * 2 * (a + dm / 2).cos() * (dm / 2).sin() / (a.sin() * j2)
    )
    dcH = -dt + dd * (M - K).sin() / a.sin() + d1 * dm.sin() * ds / (a.sin() * j2)
    cost = (
        dm
        - dk
        + dz * (1 + v.SC + v.SA * (v.C - v.A).cos())
        + dd * (1 - v.SA * A.cos())
        + dj * (1 - v.S)
        - 2 * v.S * dy
        + v.SH * dcH
    )
    xx = v.X + dy + dj
    cost += (
        xx * v.S * (2 * ((dm + b) / 2).sin() * (r / 2).sin() / ((b - prev) / 2).cos())
    )
    return cost, v.j - dj, xx


def residual(s):
    a = s.j * A(".8") - A(".015")
    tau = pi / 2 - s.u
    base = (
        s.cost(s.delta) - s.X * (s.S - 1) + 2 * s.gamma * (s.support(s.f - s.gamma) - 1)
    )
    extra = -a
    x = extra + s.gamma
    m = 2 * (s.gamma.sin() + (extra / 2).tan() * s.gamma.cos())
    vals = [s.delta + a, s.j + m * (s.L + x).sin() / s.L.sin(), s.j]
    for i, (dj, dm) in enumerate(
        [
            (A(".045"), A("1.14") * tau),
            (A(".21"), A("1.39") * tau),
            (A(".11") + A("1.02") * tau, A("1.80") * tau),
        ]
    ):
        gap, j, x = Ftest(s, dj, dm, a)
        end = 2 * j.atan() - dm
        vals.extend([s.J - dj - s.C, s.M - dm - s.K, a + dm, end - a, x, j, base + gap])
        a = end - (A(".012") if i == 1 else A(0))
    vals.append(s.M + a - s.last)
    # Projected geometric and derivative tests at the selected merger.
    m = 2 * (s.gamma.sin() + (s.delta / 2).tan() * s.gamma.cos())
    left = s.d * (s.M - s.K).sin() - m * (s.delta + s.gamma).sin()
    xi = s.X - m * (s.L + s.delta + s.gamma).sin() / s.L.sin()
    # Sign of diagonal derivative after multiplying by positive factors.
    F = (
        m * (s.gamma - s.f).sin() * (s.D - s.M + s.delta).sin()
        - xi * s.f.sin() * (s.D - s.M).sin()
    )
    vals.extend([left, F])
    return vals


def sharp(e, y, tau):
    x = e * e
    k = 1 - 2 * x * y
    if tau < 2 * (e * ((1 - 2 * y) / (2 * k)).sqrt()).asin():
        return "cap"
    q = shrink(e, y, tau)
    if q is None:
        return "root"
    v = shape(e, y, tau, q)
    if not (0 < v.delta and v.gamma > 0 and v.delta + v.gamma < A(".5")):
        return 3
    if not (
        0 < v.L < pi
        and 0 < v.D - v.M
        and v.D - v.M + v.delta < pi
        and v.M - v.K < pi
        and v.K - v.A < pi
        and v.L + v.delta + v.gamma < pi
        and v.X > 0
    ):
        return 4
    if not (
        v.D - v.M + A("1.80") * tau < pi
        and v.last < v.D
        and v.H - v.K < pi
        and v.K - v.A < pi
    ):
        return 7
    slope = v.cost(J([0, 1]))[1]
    if not slope > 0:
        return 8
    if not v.j < A(1):
        return 10
    if not v.j < A(".01875"):
        jump = (
            2 * v.gamma * (1 - v.support(v.f - v.gamma))
            - 2
            * v.gamma.sin()
            * ((1 - v.S) * (v.L + v.gamma).sin() - v.SH * v.gamma.sin())
            / v.L.sin()
        )
        if not v.delta * slope / 2 + v.delta**3 / 12 > jump:
            return 9
    for i in range(4):
        r = v.delta * (i + A(".5 +/- .5")) / 4
        if not (v.guard(r) > 0 and 6 * v.cost(J([r, 1]))[3] < -1):
            return 41
    box = e, y, tau, q
    ctx.cap = 2
    try:
        vals = residual(shape(*[l.mid() for l in box]))
        for i, t in enumerate(box):
            vv = shape(*[J([x, int(i == k)]) for k, x in enumerate(box)])
            rr = residual(vv)
            vals = [a + r[1] * (t - t.mid()) for a, r in zip(vals, rr)]
    finally:
        ctx.cap = 4
    if vals[-1] > 0:
        return "positive"
    if not vals[-2] > 0:
        return 11
    if not (vals[2] > 0 or vals[1] > 0):
        return "neg"
    for i, a in enumerate(vals[:-2]):
        if i in [1, 2]:
            continue
        if i == 13 and not a > A(".012"):
            return 12
        if not a > 0:
            return "ang" + str(i)
    return "yes"


def run():
    todo = [([hull(".0837", ".1351"), hull(".1", ".25524"), hull(".082", ".391")], 0)]
    count = Counter()
    level = 0
    while todo:
        box, n = todo.pop()
        try:
            result = sharp(*box) if n >= 8 else 0
        except (ZeroDivisionError, ValueError):
            result = 0
        level = max(level, n)
        if result in ("cap", "root", "positive", "yes"):
            count[result] += 1
            continue
        assert n < 40, (n, box, result)
        i = max(range(3), key=lambda k: float(box[k].rad()) * [3, 3, 1][k])
        r = box[i]
        m = r.mid()
        for a in [r.upper(), r.lower()]:
            todo.append((box[:i] + [a.union(m)] + box[i + 1 :], n + 1))
    print("Leaves", sum(count.values()), count, "depth", level)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    run()
