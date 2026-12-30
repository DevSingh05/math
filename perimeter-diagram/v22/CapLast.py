"""Diameter chord comparisons after the fourth opening.

Use python-flint 0.9.0 with assertions enabled in the same directory as
AlignedSix.py. All divisions by powers of e are removed analytically.
"""

from types import SimpleNamespace
from collections import Counter
from AlignedSix import at, geometry
from AlignedSix import A, J, asinc as ratio, ctx, pi, I, cut

ctx.prec = 120
ctx.cap = 3


def asinc(z):
    b = z if isinstance(z, A) else z[0]
    if not abs(b) < A(".95"):
        raise ValueError("span")
    if abs(b) < A(".015"):
        return ratio(z)
    # scalar monotone enclosure
    if isinstance(z, A):
        a = abs(z).upper()
        if z.contains(0):
            return A(1).union(a.asin() / a)
        b = abs(z).lower()
        return (b.asin() / b).union(a.asin() / a)
    f = A(1)
    for _ in range(7):
        h = (2 / (1 + (1 - z * z).sqrt())).sqrt()
        z = z * h / 2
        f = f * h
        if abs(z[0]) < A(".015"):
            return f * ratio(z)
    raise ValueError("wide")


def scale(s):
    return s * asinc(s)


class Cap:
    def __init__(self, e, Y, Q):
        self.e = e
        self.Y = Y
        self.Q = Q
        x = e * e
        y = e * Y
        k = 1 - 2 * x * y
        self.x = x
        self.k = k
        self.y = y
        st = ((1 - 2 * y) * (2 - x * (1 + 2 * y))).sqrt() / k
        ct = (1 - x) / k
        self.st = st
        self.ct = ct
        self.ci = (1 - x * x).sqrt()
        self.tau = scale(e * st)
        self.q = scale(e * Q)
        self.cq = (1 - x * Q * Q).sqrt()
        self.qa = Q * asinc(e * Q)
        self.w = (pi / 2 + self.tau - self.q) / 2
        self.v = self.w + self.q

    def g(self, z):
        x, e, Y, k = self.x, self.e, self.Y, self.k
        s = z.sin()
        c = z.cos()
        l = (1 - (k * s) ** 2).sqrt()
        u = 2 * Y * (1 - x * self.y) * s / (l + k * c)
        K = 2 * Y * (1 - x * self.y) / (l * (l + k * c))
        N = 2 * Y * (1 - x * self.y) * k * s / l**3
        return u, K, N

    def side(self, u):
        x, e, st, ct = self.x, self.e, self.st, self.ct
        cf = (1 - 4 * x**3 * u * u).sqrt()
        sf = 2 * x * u
        l = sf * ct - st * cf
        h = cf * ct + x * sf * st
        D = (e + 2 * self.Y - 4 * x * self.Y) / self.k + (1 - x) * (
            2 * e * u * st - 4 * e * x * u * u * ct / (1 + cf)
        )
        N = (1 - x * D * D).sqrt()
        Y0 = 2 - 2 * x - h
        k = 1 - 4 * x * e * D + 4 * x * x
        sc = (-(D - 2 * e) * x * l + N * Y0) / k
        cc = ((D - 2 * e) * Y0 + N * l) / k
        n = 2 * e * sc - l
        a = Y0 + 2 * x * e * cc
        cosh = ((1 + a * h + x * n * l) / 2).sqrt()
        sh = (n * h - l * a) / (2 * cosh)
        p = N / (1 + e * D)
        U = 2 * sh * cosh / N
        V = (sc * h - x * cc * l) / N
        L = 2 * e * sh * sh + p * (2 * sh * cosh)
        M = cc * asinc(e * cc)
        dh = n * asinc(e * n)
        ah = l * asinc(e * l)
        J = (
            2
            * (((1 - e * (cc * h + sc * l)) / 2).sqrt())
            * sh
            / ((1 + e * D) / 2).sqrt()
        )
        return SimpleNamespace(**locals())

    def five(self, dual=True):
        e, x, y, st, ct, Q = self.e, self.x, self.y, self.st, self.ct, self.Q
        u, k, _ = self.g(self.w)
        t = self.side(u)
        fh = ((1 + t.cf) / 2).sqrt()
        sh = e * u / fh
        r = t.sc / t.cosh
        a = (1 - x * x * r * r).sqrt()
        h = r * fh - sh * a
        c = (1 - x * x * h * h).sqrt()
        # z=(cos((d-tau)/2)-h*cos(iota))/e
        z = (
            (1 + h)
            / (c + h * self.ci)
            * (
                e * t.cc**2 / (1 + t.sc)
                + t.sc
                * e
                / t.cosh
                * (x * x * u * u / (fh**2 * (1 + fh)) - t.sh**2 / (1 + t.cosh))
                + u / fh * a
            )
        )
        u1 = z * (1 - e**6 * z * z).sqrt()
        b = self.side(u1)
        # q,f and theta
        f = 2 * x * u * asinc(2 * x * e * u)
        theta = self.qa + f
        s0 = Q * t.cf + self.cq * t.sf
        c0 = self.cq * t.cf - x * Q * t.sf
        sd = t.cc * c0 - t.sc * s0
        cd = t.sc * c0 + x * t.cc * s0
        de = t.M - theta
        gg = (1 - 4 * x * cd + 4 * x * x).sqrt()
        sg = 2 * x * sd / gg
        gam = sg * asinc(e * sg)
        delta = de + gam
        cg = (1 - x * sg * sg).sqrt()
        u0 = sd / gg
        sig = u0 - u
        E = (1 + 2 * x) * sd**2 / (1 + cd) / gg**2
        F = 2 * E * (1 + (t.U - 2 * e) * x * k / 2) - k / 2 * (t.L + t.V * b.L)
        K = b.ah - e * asinc(x)
        om = theta - gam
        S = 2 * om - t.M - K
        self.e = e
        self.t = t
        self.b = b
        self.F = F
        self.sig = sig
        self.S = S
        self.de = de
        self.om = om
        self.delta = delta
        self.gam = gam
        self.theta = theta
        self.f = f
        self.K = K
        if not dual:
            return self
        sdelt = sd * cg + cd * sg
        cdelt = cd * cg - x * sd * sg
        d0 = b.J / self.ci
        m0 = 2 * (sg + sd * cg / (1 + cd))
        Y = (t.sc * t.h - x * t.cc * t.l) / (1 + e * (t.cc * t.h + t.sc * t.l))
        # Y=tan((c-b)/2)
        M = t.M
        H = pi / 2 - e * t.dh
        L = H - e * M
        j = t.p - e * d0 * (H - e * K).sin() / t.N
        xi = Y - j - e * m0 * (H - e * om).sin() / t.N
        V0 = (
            d0
            * (t.cc * (b.h * self.ci + x * e * b.l) - t.sc * (b.l * self.ci - e * b.h))
            - m0 * sdelt
        )
        self.d0 = d0
        self.xi = xi
        self.V0 = V0
        self.j = j
        self.m0 = m0
        self.Ya = Y

        # u derivative
        def offset(r, w, s):
            co = (1 - x * x * w * w).sqrt()
            sf = e * s / r[1]
            ang = e * (r[0].dh + st * asinc(e * st)) - scale(x * sf)
            A = x * w * w - sf * ang.sin() + 2 * y * x * st * r[0].n
            B = w * co - sf * ang.cos() + 2 * y * e * st * r[0].a
            return A + r[0].p * B, B

        left, T = offset((t, fh), h, u)
        fh1 = ((1 + b.cf) / 2).sqrt()
        h1 = (
            b.sc / b.cosh * fh1
            - e * u1 / fh1 * (1 - x * x * (b.sc / b.cosh) ** 2).sqrt()
        )
        right, _ = offset((b, fh1), h1, u1)
        dp = t.sc / t.cosh * e * t.sh
        dv = (
            h * (ct * c - x * e * st * h)
            - sh * (ct * fh + x * e * st * sh)
            + 2 * y * e * st
        )
        au = (dp * t.sc + dv * e * t.cc) / t.N - t.V * e * k / 2
        cu = -(T / t.N - t.U * x * k / 2)
        cq = t.U * x * k / 2
        gp = 2 * x * (1 - x * E) / (1 - 2 * x)
        su = -2 * (1 + gp) * x * e * k + (1 + 2 * gp) * cu - (1 + 2 * x * au)
        sq = 2 * (1 + gp) * (1 - x * e * k) + (1 + 2 * gp) * cq + t.V * x * e * k
        W = left + right - x * t.L * k / 2 + e * b.L * au + 2 * x * E * (cu - x * e * k)
        self.speed = W
        self.mspeed = W - x * F * su / sq
        # positions
        sk = b.l * self.ci - e * b.h
        ck = b.h * self.ci + x * e * b.l
        yx = -y * st + u * (ct * fh + x * e * st * sh) / fh
        ax = yx + e * (t.cc * t.cc / (1 + t.sc) - sk**2 / (1 + ck))
        # py condition from chord P and offset
        # (cb-(1-x))/(2e^3)= ((ct-(1-x))+ct*(cf-1)+x*st*sf)/(2e^3)=Y*ct-2e³ u² ct/(1+cf)+e*st*u
        Pye = t.cc - self.Y * ct + 2 * e**3 * u * u * ct / (1 + t.cf) - e * st * u
        self.yx = yx
        self.ax = ax
        self.py = Pye
        self.yy = Pye - t.cc
        self.ay = Pye - sk
        self.px = e * yx - t.sc
        A1 = sdelt**2 / (1 + cdelt) - 2 * x * u0 * u0 / (1 + cg)
        # (1-y)^2-|P|²= e² A1 (2(1-y)-e²A1) - 2Th(1-cos(q-omega))
        # sigma=(sin(gamma)-sin(f))/(2e³); sin(gamma-f)=2e³(u0*cf-u*cg)
        rad = A1 * (2 * (1 - y) - x * A1) - 2 * self.k * (cg - 2 * x * cdelt) * (
            u0 * t.cf - u * cg
        ) ** 2 / (1 + cg * t.cf + 4 * x**3 * u0 * u)
        self.rad = rad
        self.h = h
        self.u0 = u0
        self.cg = cg
        self.sg = sg
        self.h1 = h1
        self.fh = fh
        self.fh1 = fh1
        return self


def low(self, dual=True):
    e, x, y, Y = self.e, self.x, self.y, self.Y
    um, km, nm = self.g(self.w)
    up, kp, np = self.g(self.v)
    t = self.side(um)
    b = self.side(up)
    hm = ((1 + t.cf) / 2).sqrt()
    hp = ((1 + b.cf) / 2).sqrt()
    sn = (um * hp / hm + up * hm / hp) / 2
    cn = (1 - x * sn**2).sqrt()
    chi = sn * asinc(e * sn)
    fp = 2 * x * up * asinc(e * b.sf)
    fm = 2 * x * um * asinc(e * t.sf)
    zj = (fp + fm) / 2
    cj = (1 - 4 * x**3 * sn**2).sqrt()
    om = self.qa - (fp - fm) / 2
    self.chi = chi
    self.sn = sn
    self.m = t.M - chi - om
    self.t = t
    self.b = b
    self.fm = fm
    self.fp = fp
    self.om = om
    self.km = km
    self.kp = kp
    if not dual:
        return self
    Z = (1 - 4 * x * x) * sn * sn
    A0 = -e * Z / (cn * (cn + cj))

    def part(r, k, n):
        sz = 2 * e * r.sh * r.cosh
        cz = 1 - 2 * x * r.sh * r.sh
        Lp = (
            -2 * x * (1 + r.V) * (sz + r.p * cz)
            + (1 + r.p * r.p) / 2 * (2 * x * r.V - e * r.U) * sz
        )
        return (A0 + r.L) * n + k * k * Lp

    self.curv = (
        part(b, kp, np)
        + part(t, km, nm)
        - (1 - 4 * x * x) * e * sn / (2 * cn**3) * (kp - km) ** 2
    ) / 4
    Dp = b.J / (e * (om - chi - b.ah)).cos()
    Dm = t.J / (e * (om + chi + t.ah)).cos()
    fstar = sn / cn - sn * (cj - 2 * x * cn) / (1 + cn * cj + 2 * x * x * sn * sn)
    self.dm = Dm - fstar
    self.dp = Dp - fstar
    return self


def dsign(self):
    e, x, y, Y = self.e, self.x, self.y, self.Y
    # (K_plus-K_minus)/e
    sn = self.sn
    cn = (1 - x * sn * sn).sqrt()
    cj = (1 - 4 * x**3 * sn * sn).sqrt()

    def part(r, k, sign):
        ang = sign * self.om - self.chi - r.ah
        uv = e * ang
        den = uv.cos()
        sz = 2 * r.sh * r.cosh
        cz = 1 - 2 * x * r.sh**2
        Lp = (
            -e * (1 + r.V) * (e * sz + r.p * cz)
            + (1 + r.p * r.p) / 2 * (e * r.V - r.U / 2) * e * sz
        )
        zp = sign * (1 - x * e * (self.kp + self.km) / 2) - dchi * x
        return (
            Lp * sign * k + r.L * ang * sinc(uv) / den * (zp - sign * x * e * k)
        ) / den - dstar

    def sinc(w):
        return w.sin() / w if abs(w) > A(".015") else A(1) + A(0, abs(w) ** 2 / 6)

    d0 = self.g(self.w.union(self.v))[2] * self.qa / 4
    if e > 0:
        d0 = d0.intersection((self.kp - self.km) / (4 * e))
    dchi = d0 * cj / cn
    dstar = dchi / cn**2 - (dchi - 2 * x * d0) / (1 + cn * cj + 2 * x * x * sn**2)
    return part(self.b, self.kp, 1), part(self.t, self.km, -1)


def test(f, args, sc, d=0, h=42):
    try:
        val = f(*args)
        if isinstance(val, str):
            return Counter({val: 1}), d
    except (AssertionError, ZeroDivisionError, ValueError):
        val = "exc"
    if d >= h:
        raise ValueError(f.__name__, args, val, d)
    j = max(range(len(sc)), key=lambda i: float(sc[i] * args[i].rad()))
    (a, b), (c, g) = [
        test(f, args[:j] + [i] + args[j + 1 :], sc, d + 1, h) for i in cut(args[j])
    ]
    return a + c, max(b, g)


def eps(e):
    x = e * e
    u = (2 - x).sqrt() * e * (1 - x * x).sqrt() - (1 - x) * x
    s = ((1 + (1 - 4 * x * x * u * u).sqrt()) / 2).sqrt()
    r = s - (1 - x * x).sqrt() * u / s
    v = (2 - x).sqrt() * (1 - x * x * r * r).sqrt() - e * (1 - x) * r
    Y0 = r * v / (1 - x + 2 * e * x * r * v)
    if not A("1.18") < Y0 < A("1.42"):
        return 1
    if not Cap(e, Y0, A(0)).five(False).F < 0:
        return 2
    pt, yr, k, l = at(e, 0)
    Y = yr[0]
    V = pt[1]
    q = geometry(e, Y, V, 3)[4]
    if Y * (1 + 10 * e) < A("5.68") * e and q.sin() * (1 + 9 * e) < A("6") * e:
        return "direct"
    # mean value control only at small e
    if not e < A(".002"):
        return 3
    qe = geometry(J([e, 1]), yr, J([V, k[1, 0], l[1, 0]]), 3)[4]
    if yr[1] * (1 + 10 * e) + 10 * Y < A("5.68") and qe[1] * (1 + 9 * e) + 9 * q < A(
        "6"
    ):
        return "mean"
    return 4


def side(r):
    return (
        r.N > A(".5")
        and r.D > 0
        and r.sc > 0
        and r.a > 0
        and r.n > 0
        and r.l < 0
        and abs(r.e * r.n) < A(".24")
        and abs(r.e * r.l) < A(".2")
        and r.cc > 0
        and r.cosh > 0
        and r.sh > 0
        and r.V > 0
    )


def mapbox(e, v, w):
    return e, v / (1 + 10 * e), w / (1 + 9 * e)


def outside(e, y):
    return y < A("1.18") or e * y > A(".26")


def family(e, v, w):
    e, y, q = mapbox(e, v, w)
    if outside(e, y):
        return "out"
    Y = low(Cap(e, y, q), False)
    t = Y.t
    b = Y.b
    if not Y.w > 0 or not Y.v < A(".97") or not Y.v < pi / 2 - Y.tau:
        return 1
    if not side(t) or not side(b) or not t.h > 0 or not b.h > 0:
        return 2
    if (
        not 2 * e**3 * Y.kp < A(".05")
        or not e * b.u < 1 - 2 * e * y
        or not e * Y.sn < A(".37")
    ):
        return 3
    # d+eta_minus>0 by (d+eta_plus)/2 > (f_plus-f_minus)/2
    if not b.sc / b.cosh > e * (
        b.u / ((1 + b.cf) / 2).sqrt() * ((1 + t.cf) / 2).sqrt()
        - t.u / ((1 + t.cf) / 2).sqrt() * ((1 + b.cf) / 2).sqrt()
    ):
        return 4
    return "ok"


def lowtail(e, v):
    e, y, Q = mapbox(e, v, A("4.5"))
    if outside(e, y):
        return "out"
    if not low(Cap(e, y, Q), False).m < 0:
        return 1
    e, y, Q = mapbox(e, v, A("10.5"))
    if not Cap(e, y, Q).five(False).de < 0:
        return 2
    return "ok"


def signup(e, v, w):
    e, y, q = mapbox(e, v, w)
    if outside(e, y):
        return "out"
    Y = Cap(e, y, q).five(False)
    if not Y.w > 0 or not Y.v < pi / 2 - Y.tau:
        return 1
    if not side(Y.t) or not side(Y.b):
        return 2
    if not 2 * e**3 * Y.t.u < A(".02") or not Y.t.h > 0 or not Y.b.h > 0:
        return 3
    if not 2 * e**3 * Y.g(Y.w)[1] < A(".05"):
        return 4
    if not -1 < e * Y.de < 1:
        return 5
    return "ok"


def first(e, v, w):
    e, y, q = mapbox(e, v, w)
    if outside(e, y):
        return "out"
    z = low(Cap(e, y, q))
    if not z.curv > 1:
        return 1
    if z.m < 0:
        return "post"
    if z.dp.contains(0) or z.dm.contains(0):
        p, m = dsign(z)
        if z.dp.contains(0) and not p < 0:
            return 2
        if z.dm.contains(0) and not m > 0:
            return 3
    return "ok"


def inter(e, v, w):
    e, y, q = mapbox(e, v, w)
    if outside(e, y):
        return "out"
    z = Cap(e, y, q).five(False)
    if z.S < 0 or z.de < 0:
        return "outer"
    if z.F < 0 or z.F > 0:
        return "none"
    if not 1 < q < A("4.8") or not y > 2 or not z.de > 1 or not e * z.delta < A(".4"):
        return 1
    Zq = Cap(e, y, J([q, 1])).five(False)
    D = Zq.F[1]
    if not -20 < D < -1 or not z.q < A(".30"):
        return 2
    if z.S.contains(0) or z.sig.contains(0):
        Zy = Cap(e, J([y, 1]), q).five(False)
        if z.S.contains(0) and not Zy.F[1] - D * Zy.S[1] / Zq.S[1] > 1:
            return 3
        if z.sig.contains(0) and not Zy.sig[1] - Zq.sig[1] * Zy.F[1] / D < 0:
            return 4
    return "root"


def selected(e, v, w):
    e, y, q = mapbox(e, v, w)
    if outside(e, y):
        return "out"
    z = Cap(e, y, q).five(False)
    if z.S < 0 or z.de < 0 or z.F > 0 or (z.S > 0 and z.F < 0):
        return "off"
    z = z.five()
    if not z.d0 > 0 or not z.Ya - z.xi > 0 or not e * z.delta < A(".4"):
        return 1
    if not z.V0 > 0:
        if not e < A(".01"):
            return 2
        Z = Cap(J([e.union(A(0)), 1]), y, q).five()
        if not Z.F[1] + Z.V0[1] > 0:
            return 3
    if not z.speed > 0 or not z.mspeed > 0:
        return 4
    if not z.F < 0:
        t, b = z.t, z.b
        if not b.M + z.K > 0 or not z.K < 0 or not z.om - z.gam > 0 or not z.de > 0:
            return 5
        if not e * z.t.dh < A(".2") or not e * z.b.dh < A(".2"):
            return 6
        if not z.b.sc > A(".6") or not z.t.sc > A(".6"):
            return 7
        if not z.rad > 0 or not z.px < 0 or not z.ax > 0 or not z.yx > 0:
            return 8
        for a, j in [(z.ax, z.ay), (z.yx, z.yy)]:
            if (
                not abs(e * j) < A(".4")
                or not e**2 * (a * a + j * j) < (1 - e * y) ** 2
            ):
                return 9
    return "ok"


def run(f, sc=[80, 2, 1]):
    args = [
        I("0", ".084"),
        I("1.18", "5.68"),
        I("0", "4.5" if f in (family, first) else "10.5"),
    ]
    if f == eps:
        args = args[:1]
    if f == lowtail:
        args = args[:2]
    counts, depth = test(f, args, sc[: len(args)])
    print(f.__name__, sum(counts.values()), depth, counts, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for check in [eps, family, signup, lowtail, first, inter, selected]:
        run(check)
