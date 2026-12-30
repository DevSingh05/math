"""Tilt and transition inequalities.

Run with Curve.py and python-flint 0.9.0, assertions enabled.
"""

import Curve
from flint import arb as A, arb_series as J, arb_mat as MAT, ctx

ctx.prec = 112
ctx.cap = 2
pi = A.pi()


def hull(a, b):
    return A(a).union(A(b))


class Model:
    def __init__(self, e, y, q):
        x = e * e
        self.x = x
        self.e = e
        self.y = y
        self.q = q
        self.i = x.asin()
        k = 1 - 2 * x * y
        self.k = k
        self.B = 1 / (2 * x)
        T = ((1 - 2 * y) / (2 * k)).sqrt()
        self.tau = 2 * (e * T).asin()
        self.T = T
        self.u = pi / 2 - self.tau
        self.Tc = (1 - x * T * T).sqrt()
        self.w = (pi / 2 + self.tau - q) / 2
        self.v = self.w + q

    def g(self, z):
        k, x, y = self.k, self.x, self.y
        c = (1 - (k * z.sin()) ** 2).sqrt()
        l = 2 * y * (1 - x * y) / (c + k * z.cos())
        return (2 * x * l * z.sin()).asin(), l / c

    def side(self, f):
        e = self.e
        x = self.x
        a = f - self.tau
        h = self.T * (f / 2).cos() - self.Tc * (f / 2).sin() / e
        n = h * (1 - x).sqrt()
        Sc = 2 * n * (1 - n * n).sqrt()
        Cc = 1 - 2 * n * n
        cd = 2 * n.asin()
        d = (-a.sin() / (1 - 2 * x + 2 * x * h * h)).atan() + (
            2 * x * Sc / (1 - 2 * x * Cc)
        ).atan()
        c = d + cd
        U = d - a
        R = U.sin() / Sc
        S = (c - a).sin() / Sc
        T = n / (1 - n * n).sqrt()
        L = 2 * (U / 2).sin() ** 2 + T * U.sin()
        return a, c, d, L, R, S, T

    def five(self):
        # Signed continuation of the five-arc model at u=a.
        f, K = self.g(self.w)
        b, c, d, L, R, S, T = self.side(f)
        self.b = b
        self.c = c
        self.d = d
        z = f + 2 * self.i - 2 * (self.x * c.sin() / ((d - b) / 2).cos()).asin()
        a, l, h, F, _, _, _ = self.side(z)
        self.a = a
        self.l = l
        self.h = h
        de = pi / 2 - c - self.q - f
        g = (2 * self.x * de.sin() / (1 - 2 * self.x * de.cos())).atan()
        E = (
            (1 + 2 * self.x)
            * 2
            * (de / 2).sin() ** 2
            / (1 - 4 * self.x * de.cos() + 4 * self.x**2)
        )
        self.gamma = g
        self.de = de
        self.F = 2 * E * (1 + (R - 2 * self.x) * K / 2) - K / 2 * (L + S * F)
        self.s = 2 * (self.q + f - g) - (pi / 2 - c) - a + self.i
        self.sig = self.B * (g - f)
        self.f = f
        return self

    def dual(self):
        a = self.a
        b = self.b
        m = self.c
        dm = self.d
        p = self.l
        dp = self.h
        A0 = a - pi / 2
        H = pi / 2 - dm
        C = dp - pi / 2
        D = pi / 2 - b
        K = a - self.i
        M = pi / 2 - m
        L = p - pi / 2
        omega = self.q + self.f - self.gamma
        delta = self.de + self.gamma
        Y = ((D - M) / 2).tan()
        d0 = (
            2
            * ((L - A0) / 2).sin()
            * ((C - A0) / 2).sin()
            / ((L - C) / 2).cos()
            / (K - A0).sin()
        )
        m0 = 2 * (self.gamma.sin() + (self.de / 2).tan() * self.gamma.cos())
        j = ((H - M) / 2).tan() - (d0 * (H - K).sin() - m0 * (H - omega).sin()) / (
            H - M
        ).sin()
        margin = d0 * (M - K).sin() - m0 * delta.sin()
        return d0, j, margin

    def geom(self):
        A0 = self.a - pi / 2
        H = pi / 2 - self.d
        C = self.h - pi / 2
        D = pi / 2 - self.b
        K = self.a - self.i
        M = pi / 2 - self.c
        L = self.l - pi / 2
        y = self.y
        yx = (
            -y * self.tau.sin()
            + 2 * self.B * (self.f / 2).sin() * (self.f / 2 - self.tau).cos()
        )
        px = yx - self.c.sin()
        ax = px + K.cos()
        py = A(".5") - (self.d / 2).sin() ** 2 / self.x
        ay = A(".5") - (self.a / 2).sin() ** 2 / self.x
        yy = -A(".5") + (self.b / 2).sin() ** 2 / self.x
        omega = self.q + self.f - self.gamma
        strict = [
            C - A0,
            L - C,
            K - L,
            -K,
            omega - self.gamma,
            self.q - omega + self.gamma,
            self.f,
            M - omega - self.gamma,
            H - M,
            D - H,
            pi + C - D,
            self.a + self.d,
            -self.a,
            self.d,
            -self.b,
            A(".2") - self.d,
            A(".2") - self.h,
            A(".4") - abs(ay),
            A(".4") - abs(yy),
            -px,
            ax,
            yx,
            (1 - y) ** 2 - px**2 - py**2,
            (1 - y) ** 2 - ax**2 - ay**2,
            (1 - y) ** 2 - yx**2 - yy**2,
        ]
        return strict

    def low(self, curvature=False):
        # Two cuts at the prescribed vertices.
        f, K = self.g(self.w)
        F, U = self.g(self.v)
        Z = (f + F) / 2
        chi = (self.B * Z.sin()).asin()
        b, c, d, L, R, S, T = self.side(f)
        self.m = pi / 2 - chi - self.q + (F - f) / 2 - c
        self.chi = chi
        if not curvature:
            return self

        def N(v):
            k = self.k
            x = self.x
            y = self.y
            return (
                2
                * y
                * (1 - x * y)
                * k
                * v.sin()
                / ((1 - (k * v.sin()) ** 2).sqrt() ** 3)
            )

        m = (1 - 4 * self.x * self.x) * chi.sin() / (2 * chi.cos() ** 3)
        A0 = 1 - Z.cos() / chi.cos()

        def part(f, K, N):
            a, c, d, L, R, S, T = self.side(f)
            z = d - a
            Lp = -(z.sin() + T * z.cos()) * (S + 1) + ((1 + T * T) / 2) * z.sin() * (
                S - self.B * R
            )
            return (A0 + L) * N + K * K * Lp / self.B

        self.curv = (
            part(f, K, N(self.w)) + part(F, U, N(self.v)) - m * (K - U) ** 2
        ) / 4
        a, l, h, F1, R1, S1, T1 = self.side(F)
        om = self.q + (f - F) / 2
        D = (
            2
            * ((l - a) / 2).sin()
            * ((h - a) / 2).sin()
            / ((l - h) / 2).cos()
            / (pi / 2 + om - chi - a).sin()
        )
        E = (
            2
            * ((c - b) / 2).sin()
            * ((d - b) / 2).sin()
            / ((c - d) / 2).cos()
            / (pi / 2 - om - chi - b).sin()
        )
        rate = chi.tan() - ((chi - Z) / 2).tan()
        self.rD = D - rate
        self.rE = E - rate
        return self


def rec(z, f, sc, d=0):
    if d >= 8:
        if f(*z) == 1:
            return 1, d
    if d >= 30:
        raise Exception("failed", f.__name__, f(*z), z)
    k = max(range(3), key=lambda j: z[j].rad() * sc[j])
    v = z[k]
    m = v.mid()
    z1 = z[:]
    z1[k] = v.lower().union(m)
    z2 = z[:]
    z2[k] = m.union(v.upper())
    l, a = rec(z1, f, sc, d + 1)
    r, b = rec(z2, f, sc, d + 1)
    return l + r, max(a, b)


def boxes(q):
    return [hull(".0837", ".1351"), hull(".1", ".256"), hull("0", q)]


def speed(z):
    # Cap derivatives after cancellation of the linear trigonometric terms.
    x = z.x
    B = z.B
    f, K = z.g(z.w)
    b, c, d, L, R, S, T = z.side(f)
    e = 2 * (x * c.sin() / ((d - b) / 2).cos()).asin() - f
    f2 = 2 * z.i - e
    a, l, h, F, R1, S1, T1 = z.side(f2)
    tau = z.tau
    u = 4 * x * z.y * tau.sin()
    h0 = -K * x

    def offset(f, e, d, T):
        C = (
            2 * (e / 2).sin() ** 2
            - 2 * (f / 2).sin() * (d + tau - f / 2).sin()
            + u * d.sin()
        )
        S = e.sin() - 2 * (f / 2).sin() * (d + tau - f / 2).cos() + u * d.cos()
        return C + T * S, S

    p, r = offset(f, e, d, T)
    v, _ = offset(f2, 2 * (x * l.sin() / ((h - a) / 2).cos()).asin() - f2, h, T1)
    ah = 2 * ((d + b) / 2).sin() * ((d - b) / 2).sin()
    av = (
        2 * (e / 2).sin() * (tau + e / 2).cos()
        - 2 * (f / 2).sin() * (tau - f / 2).cos()
        + u
    )
    au = (ah * c.sin() + av * c.cos()) / (c - d).sin() + S * h0
    cu = -B * (r / (c - d).sin() + R * h0)
    cq = R * K / 2
    aq = S * h0
    de = z.de
    fac = (1 + 2 * x) * 2 * (de / 2).sin() ** 2 / (1 - 4 * x * de.cos() + 4 * x * x)
    gp = (1 - fac) / (B - 1)
    su = 2 * (1 + gp) * h0 + (1 + 2 * gp) * cu - (1 + au)
    sq = 2 * (1 + gp) * (1 + h0) + (1 + 2 * gp) * cq - aq
    W = B * (p + v + L * h0 + F * au) + 2 * fac * (cu + h0)
    return W, -su / sq, W - z.F * su / sq


def faces(e, y, q):
    z = Model(e, y, q).five()
    if z.de < 0 or z.s < 0 or z.F > 0 or (z.s > 0 and z.F < 0):
        return 1
    if not z.F < 0:
        if not (
            y > A(".19")
            and q > A(".10")
            and q < A(".30")
            and z.de > A(".15")
            and z.de + z.gamma < A(".4")
        ):
            return 2
        dq = Model(e, y, J([q, 1])).five()
        if not dq.F[1] < -A(".2"):
            return 3
        if not z.s > 0 or not (z.sig > 0 or z.sig < 0):
            dy = Model(e, J([y, 1]), q).five()
            if not z.s > 0 and not dy.F[1] - dq.F[1] * dy.s[1] / dq.s[1] > A(".2"):
                return 4
            if (
                not (z.sig > 0 or z.sig < 0)
                and not dy.sig[1] - dq.sig[1] * dy.F[1] / dq.F[1] < 0
            ):
                return 5
        if not all(w > 0 for w in z.geom()):
            return 6
    if not all(w > 0 for w in z.dual()):
        return 7
    W, T, R = speed(z)
    if not W > 0 or not R > 0:
        return 8
    return 1


def bottom(e, y, q):
    z = Model(e, y, q).low(True)
    if not z.curv > A(".02"):
        return 2
    if z.m < 0:
        return 1
    if not (z.rD > 0 or z.rD < 0):
        if not Model(e, y, J([q, 1])).low(True).rD[1] < 0:
            return 3
    if not (z.rE > 0 or z.rE < 0):
        if not Model(e, y, J([q, 1])).low(True).rE[1] > 0:
            return 4
    return 1


def base(e, y, q):
    z = Model(e, y, q)
    if not (0 < z.w < pi / 2 and 0 < z.v < z.u):
        return 2
    for v in (z.w, z.v):
        f, K = z.g(v)
        b, c, d, L, R, S, T = z.side(f)
        if not (
            0 < f < z.tau < A(".2")
            and 0 < K / z.B < A(".05")
            and 0 < d < A(".25")
            and A(".5") < c - d < pi / 2
            and c < pi / 2
        ):
            return 3
        if not z.B * f < 1 - 2 * y:
            return 4
        if not d + z.g(z.w)[0] > z.tau:
            return 5
    return 1


def upper(e, y, q):
    z = Model(e, y, q).five()
    if not (
        0 < z.w < pi / 2
        and z.v < z.u
        and 0 < z.f < z.tau < A(".2")
        and 0 < -z.a < A(".2")
    ):
        return 2
    for eta, c, d in [(z.b, z.c, z.d), (z.a, z.l, z.h)]:
        if not (0 < d < A(".25") and A(".5") < c - d < pi / 2 and c < A("1.8")):
            return 3
    if not z.g(z.w)[1] / z.B < A(".05"):
        return 4
    if not z.s > 0 and not z.s < 0 and not z.de > 0:
        return 5
    return 1


def edges(n):
    for i in range(n):
        e = A(".0837") + A(".0514") * (i + A(".5 +/- .5")) / n
        x = e * e
        a0 = (
            (1 - x).asin()
            + 2 * x.asin()
            - (2 * x * ((1 - x).asin() + x.asin()).cos()).asin()
        )
        beta = (1 - x).asin()
        da = 2 * x.asin() - (2 * x * (beta + x.asin()).cos()).asin()
        y0 = (da / 2).sin() * (beta + da / 2).cos() / (x * a0.sin())
        assert A(".1") < y0 < A(".15"), (e, y0)
        assert Model(e, y0, A(0)).five().F < 0
    for i in range(128):
        e = A(".0837") + A(".0514") * (i + A(".5 +/- .5")) / 128
        for j in range(32):
            y = A(".1") + A(".156") * (j + A(".5 +/- .5")) / 32
            assert Model(e, y, A(".22")).low().m < 0
            assert Model(e, y, A(".52")).five().de < 0


def profit(e, y, q):
    z = Model(e, y, q).five()
    if z.de < 0 or z.s < 0 or z.F < 0:
        return 1
    dq = Model(e, y, J([q, 1])).five()
    if not dq.F[1] > -1:
        return 2
    if not z.s > 0:
        dy = Model(e, J([y, 1]), q).five()
        if not dy.F[1] - dq.F[1] * dy.s[1] / dq.s[1] > A(".50"):
            return 3
    return 1


def der(e, y, q):
    def col(j):
        v = [J([u, int(k == j)]) for k, u in enumerate((e, y, q))]
        z = Model(*v).five()
        return z.F[0], z.s[0], z.F[1], z.s[1]

    return [col(j) for j in range(3)]


def solve(e, y, q, n=4):
    for j in range(n):
        _, (_, _, a, b), (_, _, c, d) = der(e, y, q)
        z = Model(e, y, q).five()
        det = a * d - b * c
        y = (y - (d * z.F - c * z.s) / det).mid()
        q = (q - (a * z.s - b * z.F) / det).mid()
    return y, q


def slope(e, y, p, q):
    # Reuse the Jacobian enclosure on the stationary equality.
    J0, _ = Curve.diff([e, y, p, q])
    J0[1, 3] = 0
    A0 = Curve.mat(J0, range(3), [1, 2, 3])
    de = Curve.mat(J0, range(3), [0])
    return -(A0.inv() * de)[0, 0]


def center(e, y, q, n):
    return solve(e, y, q, n)


def bound(e, y, q, r):
    x = e.mid()
    Y = y + A(0, r)
    Q = q + A(0, r)
    z = Model(x, y, q).five()
    h = der(e, Y, Q)
    (_, _, u, v), (_, _, a, b), (_, _, c, d) = h
    L = MAT([[a, c], [b, d]])
    D = MAT([[a.mid(), c.mid()], [b.mid(), d.mid()]]).inv()
    residual = MAT([[1, 0], [0, 1]]) - D * L
    drift = D * MAT([[u], [v]])
    pos = D * MAT([[z.F], [z.s]])
    for j in range(2):
        assert (
            abs(pos[j, 0])
            + e.rad() * abs(drift[j, 0])
            + r * sum(abs(residual[j, k]) for k in range(2))
            < r
        )
    assert A(".19") < Y < A(".256") and A(".1") < Q < A(".2")
    return Y, (c * v - d * u) / (a * d - b * c)


def inspect(e, y, p, q, trend):
    global prev
    if prev is None:
        prev = center(e.mid(), A(".204"), A(".133"), 5)
    prev = center(e.mid(), *prev, 2)
    Y, dY = bound(e, *prev, 2 * e.rad())
    dy = slope(e, y, p, q)
    grad = 2 * (Y - y) + e * (1 - e * e) * (dY - dy)
    if not grad > 0:
        m = e.mid()
        for w in (e.lower().union(m), m.union(e.upper())):
            bound2 = 2 * (Y - y) + w * (1 - w * w) * (dY - slope(w, y, p, q))
            assert bound2 > 0, (w, bound2.lower())
        return
    assert grad > 0, (e, grad)


def last():
    t = A(".496471981302756540772351 +/- 1.01e-24")
    R = A(".501727096442198723785905 +/- 1.01e-24")
    e = ((1 - 2 * t) / (2 - 2 * t)).sqrt()
    y, q = center(e.mid(), A(".204"), A(".133"), 6)
    Y, _ = bound(e, y, q, A("1e-20"))
    gap = 1 - t - Y * (1 - 2 * t) - R
    assert A(".000361585501290049315") < gap < A(".000361585501290049317")
    assert (1 - t - R) / (1 - 2 * t) < A(".256")
    print("Terminal width", gap.str(22))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for qmax, test, sc in [
        (".22", base, [4, 2, 1]),
        (".52", upper, [4, 2, 1]),
        (".22", bottom, [4, 2, 1]),
        (".52", faces, [4, 5, 1]),
        (".52", profit, [4, 5, 1]),
    ]:
        print(test.__name__, rec(boxes(qmax), test, sc), flush=True)
    edges(8192)
    last()
    prev = None
    Curve.test(4096, inspect)
    print("All tilt and width estimates passed.")
