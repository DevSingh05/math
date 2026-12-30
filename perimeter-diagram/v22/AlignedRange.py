"""Comparison with the aligned branch in the upper range of half-gaps.

Run with python-flint 0.9.0 beside AlignedSix.py. All tests are on
closed intervals. Formal series are used for derivatives only.
"""

from AlignedSix import A, J, I, ctx, cut, asinc

ctx.prec = 128
ctx.cap = 3


def general(y, h, N, V):
    s = y * h
    x = N * s * s
    k = 1 - 2 * x * y
    ct = (1 - s * s).sqrt()
    C = k * ct
    sv = s * V
    cg = (1 - sv * sv).sqrt()
    Cg = (1 - 4 * x * x * sv * sv).sqrt()
    r = cg + 2 * x * sv * sv / (1 + Cg) - y
    w = ((r * r - y * y) / k).sqrt()
    cw = (1 - x * x * w * w).sqrt()
    z = s * (y - x * w * w) + ct * w * cw
    j0 = ct * (1 - N * h * s * w * w) - h * w * cw
    j = y * j0
    L = k + 2 * s * N * z
    sd = s * L
    cd = (1 - sd * sd).sqrt()
    ci = (1 - x * x).sqrt()
    sk0 = N * s * h * cd - ci * h * L
    sk = y * sk0
    ck = ci * cd + x * sd
    LA = 2 * s * N * ci * cd - (1 - 2 * x * x) * L

    def side(L, XX):
        ch = (1 - s * s * L * L).sqrt()
        value = y * (1 - x * y) + k * s * XX - x * XX**2
        D0 = 4 * C * (1 - x * y + k * h * XX - N * h * s * XX**2) / (ch + C) + N * h * s
        D = y * D0
        H = (1 - D * D).sqrt()
        Y = 2 * C - ch
        N2 = 1 - 4 * x * D + 4 * x * x
        sc = (-(D - 2 * x) * s * L + H * Y) / N2
        cc0 = ((D0 - 2 * N * h * s) * Y + H * h * L) / N2
        cc = cc0 * y
        U = 2 * s * N * sc - L
        cb = Y + 2 * x * cc
        X = (cb + cc) / (1 + D)
        T = (s * U + sc) / (1 + D)
        dual = -2 * T * L - 8 * X * s * N * value / (C + ch) + 2 * s * N
        return sc, cc, U, cb, X, T, dual, cc0

    sm, cm, b, cb, Xm, Tm, Dm, cm0 = side(L, -z)
    sp, cp, dp, cdp, Xp, Tp, Dp, cp0 = side(LA, ck - z)
    m = 2 * V * (Cg + 2 * x * cg) / (cg + Cg)
    co = (cd * z - sd * j) / r
    G = Dp - Dm - m * co
    # S=sin(M-q_*)/y - sin(delta)/y
    gap = (cm0 * z - sm * j0) / r
    slack = gap - h * V
    margin = Dp / ci * (cm0 * ck - sm * sk0) - m * gap
    Wu = 2 * (Tm * z + Xm * j - Tp * (ck - z) - Xp * (j - sk))
    return locals()


def par(y, h, N):
    return A(4) - A("7") * y - A(".10"), A(4) - A("5") * y + A(".10")


def divide(args, f, sc, dep=0, limit=28):
    try:
        r = f(*args)
        if r == True:
            return 1, dep
    except (ValueError, AssertionError, ZeroDivisionError) as e:
        r = repr(e)
    if dep >= limit:
        raise RuntimeError(f.__name__, args, r)

    def size(i):
        return float(args[i].rad()) * sc[i]

    i = max(range(len(args)), key=size)
    (a, h), (b, l) = [
        divide(args[:i] + [u] + args[i + 1 :], f, sc, dep + 1, limit)
        for u in cut(args[i])
    ]
    return a + b, max(h, l)


def cross(y, h, N):
    lo, hi = par(y, h, N)
    if not (general(y, h, N, lo)["G"] > 0 and general(y, h, N, hi)["G"] < 0):
        return "G"
    if not general(y, h, N, J([I(lo, hi), 1]))["G"][1] < -A(".25"):
        return "derivative"
    return True


def root(y, h, N):
    lo, hi = par(y, h, N)
    v = I(lo, hi)
    mid = v.mid()
    p = general(y, h, N, J([v, 1]))
    gp = p["G"][1]
    if not gp < 0:
        return v
    for _ in range(3):
        f = general(y, h, N, mid)["G"]
        v = v.intersection(mid - f / gp)
        mid = v.mid()
    return v


def linecheck(y, N):
    h = A(".34")
    return general(y, h, N, root(y, h, N))["slack"] < 0


def stable(y, h, N):
    v = root(y, h, N)
    g = general(y, h, N, v)
    if g["slack"] > 0 or g["slack"] < 0:
        return True
    dh = general(y, J([h, 1]), N, v)
    dn = general(y, h, J([N, 1]), v)
    dv = general(y, h, N, J([v, 1]))
    dvh = -(h * dh["G"][1] - 2 * N * dn["G"][1]) / dv["G"][1]
    test = h * dh["slack"][1] - 2 * N * dn["slack"][1] + dv["slack"][1] * dvh
    return test < 0


def secondary(y, h, N):
    V = root(y, h, N)
    g = general(y, h, N, V)
    (
        s,
        x,
        k,
        C,
        Wu,
        L,
        b,
        dp,
        LA,
        j0,
        r,
        z,
        m,
        cg,
        Cg,
        cm,
        sm,
        cp,
        sp,
        sd,
        cd,
        ci,
        cb,
        sk,
        ck,
        Dp,
        Dm,
    ) = [
        g[t]
        for t in "s x k C Wu L b dp LA j0 r z m cg Cg cm sm cp sp sd cd ci cb sk ck Dp Dm".split()
    ]
    if not Wu > 0:
        return "Wu"
    if not (
        s * V < A(".32")
        and 2 * x * s * V < A(".007")
        and A(".65") < r
        and A(".57") < z
        and 0 < j0
        and y * j0 < A(".5") * z
        and x < A(".010")
        and L > 0
        and s * L < A(".16")
        and b < 0 < dp
        and LA < 0
        and g["cm0"] > 0
        and g["cp0"] > 0
        and sm > A(".7")
        and sp > A(".7")
        and Dp > 0
    ):
        return "geom"
    sinL = cd * sm - sd * cm
    cosL = sd * sm + cd * cm
    sinb = cb * sm - s * b * cm
    cosb = cb * cm + s * b * sm
    if not (
        sinL > A(".75")
        and sinb > A(".79")
        and s * m < A(".32")
        and cm < A(".64")
        and A(".94") < cg
        and Cg > A(".9999")
    ):
        return "angles"
    J = sinL / (1 + cosL) - s * Dp / sinL
    hi = A("1.1")
    if not (
        J > 0
        and J * (1 + cm * hi.sin() + sm * hi.cos()) > sm * hi.sin() - cm * hi.cos()
    ):
        return "J"
    return True


def cap(y, h):
    # Here h denotes e/y and st is sin(tau)/e.
    e = y * h
    if e > A(".084"):
        return True
    k = 1 - 2 * e * e * y
    st = ((1 - 2 * y) * (2 - e * e * (1 + 2 * y))).sqrt() / k
    if h * st > A(".34"):
        return True
    v = root(y, h * st, 1 / (st * st))
    return A("4.5") - 11 * y < v * st < A("6.5") - 13 * y


# Side pairs store even part and odd part divided by the ordinate.
class Pair:
    def __init__(self, x, y=0):
        self.x = x
        self.y = y

    def __add__(self, a):
        if isinstance(a, Pair):
            return Pair(self.x + a.x, self.y + a.y)
        return Pair(self.x + a, self.y)

    __radd__ = __add__

    def __neg__(self):
        return Pair(-self.x, -self.y)

    def __sub__(self, a):
        return self + (-a)

    def __rsub__(self, a):
        return (-self) + a

    def __mul__(self, a):
        if isinstance(a, Pair):
            x, y = self.x, self.y
            return Pair(x * a.x + Pair.w * y * a.y, x * a.y + y * a.x)
        return Pair(self.x * a, self.y * a)

    __rmul__ = __mul__

    def inv(self):
        den = self.x * self.x - Pair.w * self.y * self.y
        return Pair(self.x / den, -self.y / den)

    def __truediv__(self, a):
        if isinstance(a, Pair):
            return self * a.inv()
        return Pair(self.x / a, self.y / a)

    def __rtruediv__(self, a):
        return self.inv() * a

    def sqrt(self):
        h = ((self.x + (self.x * self.x - Pair.w * self.y * self.y).sqrt()) / 2).sqrt()
        return Pair(h, self.y / (2 * h))

    def get(self, b=0):
        return self.x + self.y * b


def setup(y, h, N, V):
    s = y * h
    x = N * s * s
    k = 1 - 2 * x * y
    ct = (1 - s * s).sqrt()
    C = k * ct
    cg = (1 - s * s * V * V).sqrt()
    Cg = (1 - 4 * x * x * s * s * V * V).sqrt()
    r = cg + 2 * x * s * s * V * V / (1 + Cg) - y
    w0 = ((r * r - y * y) / k).sqrt()
    cw = (1 - x * x * w0 * w0).sqrt()
    z0 = s * (y - x * w0 * w0) + ct * w0 * cw
    js = ct * (1 - N * h * s * w0 * w0) - h * w0 * cw
    return locals()


def rays(y, h, N, V, ratio):
    b0 = setup(y, h, N, V)
    s, x, k, ct, C, cg, Cg, r, z0, js = [
        b0[t] for t in "s x k ct C cg Cg r z0 js".split()
    ]
    b = ratio * js
    w = y * y * b * b
    Pair.w = w
    z = (r * r - w).sqrt()
    z1 = (
        (1 + r) * (1 + s * h * V * V * (1 / (1 + cg) - 2 * x / (1 + Cg))) + y * b * b
    ) / (1 + z)
    # K on two sides
    a = k * h + 2 * N * h * s * z
    c0 = -(1 - x * y) + N * h * s * (1 + r * r) + k * h * z

    def side(B):
        c = c0 + C * B
        d = C + 2 * x * y * B
        hyp = y * y * a * a + d * d
        sk = (d * c - a * (hyp - (y * c) ** 2).sqrt()) / hyp
        ck = (1 - (y * sk) ** 2).sqrt()
        ck1 = sk**2 * y / (1 + ck)
        return sk, ck1

    sk1, ck1 = side(b)
    sk2, ck2 = side(-b)
    S = -(sk1 + sk2) / 2
    W = (ck1 + ck2) / 2
    ck = 1 - y * W
    Le = S / ck
    ax = z1 - W
    u = 2 * s * N * y * ax - k
    sa = s * u
    ca1 = (1 - (sa + 2 * x * y * b * y * Le * I(0, 1)) ** 2).sqrt()
    ca2 = (1 - (sa - 2 * x * y * b * y * Le * I(0, 1)) ** 2).sqrt()
    ca = (ca1 + ca2) / 2
    B = -sa / ca
    K = 1 / (1 + B * y * Le)
    den = ck * ck - w * (y * Le * K) ** 2
    Te = -Le * (ck * ck + w * K * K) / den
    To = (ck * K * (1 + (y * Le) ** 2)) / den
    Tone = (ck * (-B * Le * K + y * K * Le * Le + W) + w * y * Le * Le * K * K) / den
    Z = Pair(y * Te, To)
    aodd = y * Le * K  # = odd part of A_x
    ax1 = Pair(z1 - W, Le * K)
    ax = Pair(y * ax, aodd)
    sa = Pair(sa, 2 * x * aodd)
    ca = Pair(ca, B * 2 * x * aodd)
    # recalc ca with sharper bounds
    caa = (1 - sa * sa).sqrt()
    ca = Pair(ca.x.intersection(caa.x), caa.y)
    Y = 2 * C - ca
    A0 = 4 * C * (y * (1 - x * y) + k * s * ax - x * ax * ax) / (C + ca) + x
    W0 = ((1 - A0) / (1 + A0)).sqrt()
    T0 = sa * Z + ca
    n2 = 1 - 4 * x * A0 + 4 * x * x
    # 1-C² = s² k²+4xy(1-xy)
    U = 2 * s * N * ax - k
    res = (
        2 * (s * k * k + 4 * N * s * y * (1 - x * y)) * (1 - 2 * x)
        + (2 + 6 * x - 4 * x * x) * N * s
        + (4 * x - 6) * N * s * A0
        - 2 * C * (1 + 2 * x) * U * W0
    )
    d0 = res / n2
    D = d0 / T0
    # derivatives wrt j
    unit = Pair(A(0), A(1))
    kp = (ca + sa * unit / z) / (T0 * Pair(ck, aodd))
    ap = ca * (unit / z - Z) / T0
    zp = (1 + Z * Z) * kp
    da = -2 * C * sa * ap / ca
    d_ca = -sa * (2 * x) * ap / ca
    d_T = d_ca + sa * zp + 2 * x * ap * Z
    d_np = (4 * x - 6) * N * s * da - 2 * C * (1 + 2 * x) * (
        2 * s * N * ap * W0 - U * W0 * da / (1 - A0 * A0)
    )
    d_d0 = (d_np + 4 * x * da * d0) / n2
    d_D = (d_d0 - D * d_T) / T0
    R = 2 * D.x
    U1 = 2 * (D * Z).y
    U2 = 2 * (d_D * Z + D * zp).x
    RD = 2 * d_D.y
    T = (R**2 + w * U1**2).sqrt()
    Q = To + (D.y / D.x) * y * Te
    Qone = Tone + D.y / D.x * Te
    Q = Q.intersection(1 + y * Qone)
    E = z1 - z * Qone
    first = E * (1 + z * Q) / ((1 + w * Q * Q) * (1 + r * Q / (1 + w * Q * Q).sqrt()))
    m = 2 * V * (Cg + 2 * x * cg) / (cg + Cg)
    g = (T / 2 - 2 * x * V) / Cg
    gd = (m / 2 - 2 * x * V) / Cg
    mdiff = (
        s
        * h
        * (gd + g)
        * (gd - g)
        * 2
        / (Cg * (1 + (s * g) ** 2) * (1 + (s * gd) ** 2))
    )
    RC = 1 / (1 + w * Q * Q).sqrt()
    delta0 = w * E * (1 + z * Q) / (1 + w * Q * Q) / (z + r * RC) + mdiff * RC
    dm = -delta0 * RD + (first - mdiff * Q * RC) * U2
    ty = RD + Q * U2
    return locals()


def slack(t):
    Pair.w = t["w"]
    (
        s,
        U,
        h,
        ca,
        ct,
        x,
        k,
        ax1,
        N,
        ax,
        C,
        B,
        Le,
        K,
        z,
        z1,
        W,
        b,
        aodd,
        y,
        r,
        ck,
        den,
        Q,
        RC,
        D,
    ) = (
        t[key]
        for key in "s U h ca ct x k ax1 N ax C B Le K z z1 W b aodd y r ck den Q RC D".split()
    )
    ca1 = s * U * U * h / (1 + ca)
    C1 = h * s / (1 + ct) + 2 * x * ct
    S1 = ((ca1 + C1 + 2 * (-x + k * h * ax1 - N * h * h * ax * ax)) / (ca + C)).x
    a = -B * Le * K * z
    Wm = W + b * aodd
    align = (S1 * z - y * b * b / (r + z) + b * (a - z1 + Wm)) / r
    T1 = (S1 + W) / ck + Le * y * b * b * K * K * (1 + y * y * Le * Le) / den
    R1 = (y * b * b * Q * Q * RC * RC) / (1 + RC)
    L1 = (T1 * RC - R1) - (1 + y * T1) * RC * (W + abs(b) * (aodd + abs(D.y / D.x)))
    return align, L1


def arc(y, h, N, t):
    V = I(*par(y, h, N))
    dd = rays(y, h, N, V, t)
    aligned = rays(y, h, N, V, A(1))
    if not dd["dm"] > 0:
        return "cost"
    if not dd["E"] > 0:
        return "angle"
    if not dd["ty"] > 0:
        return "growth"
    if not dd["Q"] > 0:
        return "orientation"
    if not dd["S"] > 0 or not dd["u"] < 0 or not dd["ck"] > A(".5"):
        return "sign"
    if not slack(dd)[1] > slack(aligned)[0]:
        return "room"
    if not dd["R"] > 1:
        return "resultant"
    if not dd["js"] > 0 or not dd["z"] > 0 or not dd["z1"] > 0:
        return "single"
    if not dd["T"] * dd["s"] < A(".42"):
        return "width"
    y, h, N, s, x, k, ct, ck, b = map(dd.get, "y h N s x k ct ck b".split())
    for sign in [1, -1]:
        a = sign * y * b
        if not 0 < dd["ax1"].get(a):
            return "inner"
        if not dd["ax"].get(a) < A(".45") or not dd["U"].get(a) < 0:
            return "position"
        if not dd["D"].get(a) > 0:
            return "mass"
        if not A(".5") < ck + dd["aodd"] * a:
            return "ck"
        ca = dd["ca"].get(a)
        ax = dd["ax"].get(a)
        sa = dd["sa"].get(a)
        C = k * ct
        dc = dd["A0"].get(a)
        dc1 = (
            4 * C * (1 - x * y + k * h * ax - N * h * s * ax * ax) / (C + ca)
            + N * h * s
        )
        l = dd["U"].get(a)
        if not (dc1 - 2 * N * h * s) * (2 * C - ca) + h * l * (1 - dc * dc).sqrt() > 0:
            return "cos"
        if not (dc1 > 0 and dc < A(".8") and ca > A(".95")):
            return "angles"
        sc = (-(dc - 2 * x) * sa + (1 - dc * dc).sqrt() * (2 * C - ca)) / (
            1 - 4 * x * dc + 4 * x * x
        )
        if not sc > A(".5"):
            return "sin"
    return True


def fixed(y, s, x, V):
    k = 1 - 2 * x * y
    ct = (1 - s * s).sqrt()
    C = k * ct
    sv = s * V
    cg = (1 - sv * sv).sqrt()
    Cg = (1 - 4 * x * x * sv * sv).sqrt()
    r = cg + 2 * x * sv * sv / (1 + Cg) - y
    w = ((r * r - y * y) / k).sqrt()
    cw = (1 - x * x * w * w).sqrt()
    z = s * (y - x * w * w) + ct * w * cw
    L = k * s + 2 * x * z
    sd = L
    cd = (1 - sd * sd).sqrt()
    ci = (1 - x * x).sqrt()
    ck = ci * cd + x * sd
    LA = 2 * x * ci * cd - (1 - 2 * x * x) * L

    def side(L, XX):
        ch = (1 - L * L).sqrt()
        value = y * (1 - x * y) + k * s * XX - x * XX**2
        D = 4 * C * value / (ch + C) + x
        H = (1 - D * D).sqrt()
        Y = 2 * C - ch
        N2 = 1 - 4 * x * D + 4 * x * x
        sc = (-(D - 2 * x) * L + H * Y) / N2
        cc = ((D - 2 * x) * Y + H * L) / N2
        U = 2 * x * sc - L
        cb = Y + 2 * x * cc
        a = sc / ((1 + ch * cb + L * U) / 2).sqrt()
        return a * asinc(x * a) + cc.asin()

    W = side(L, -z) + side(LA, ck - z)
    return W + 2 * sv * asinc(2 * x * sv) - 2 * sv.asin()


def edge(y, h, V):
    s = y * h
    ct = (1 - s * s).sqrt()
    cg = (1 - s * s * V * V).sqrt()
    r = cg - y
    w = (r * r - y * y).sqrt()
    z = s * y + ct * w
    j0 = ct - h * w
    z1 = ((1 + r) * (1 + s * h * V * V / (1 + cg)) + y * j0 * j0) / (1 + z)
    d = (1 - 4 * y * y).sqrt()
    D = 2 + 2 * y - 4 * y * y - d
    t = d / (1 + 2 * y)
    L = (
        2 * t * (-h * s / (1 + ct) + 2 * z1)
        + 4 * (1 - 2 * y + 4 * y / (1 + d)) / (1 + 2 * y)
        - D * (1 + t * t) * (t * h - h * s / (1 + ct)) / (ct + t * s)
        - 4 * ct / (1 - 2 * s * s)
        + 2 * h * (1 - z * z - (ct - z) ** 2)
        - h * s * V**3 / (3 * cg**3)
    )
    return L


def endpoint(y, h, r):
    lo, hi = par(y, h, 0)
    V = lo + r * (hi - lo)
    return edge(y, h, V) > 1


def xcheck(xr, y, h, r):
    lo, hi = par(y, h, 0)
    V = lo + r * (hi - lo)
    s = y * h
    return fixed(y, s, J([xr * s * s, 1]), V)[1] > -A("2.5")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    y = I(0, ".267")
    h = I(0, ".34")
    n = I(0, "1.08")
    t = I(0, 1)
    print("bracket", divide([y, h, n], cross, [6, 1, 0.25]), flush=True)
    print("cap", divide([y, I(0, ".36")], cap, [6, 1]), flush=True)
    print("upper end", divide([y, n], linecheck, [7, 0.32]), flush=True)
    print("incidences", divide([y, h, n], secondary, [7, 1, 0.32]), flush=True)
    print("crossing direction", divide([y, h, n], stable, [7, 1, 0.32]), flush=True)
    print("paired sides", divide([y, h, n, t], arc, [6, 1.5, 0.36, 0.45]), flush=True)
    print("edge", divide([y, h, t], endpoint, [3, 1, 0.3]), flush=True)
    print(
        "radius dependence", divide([n, y, h, t], xcheck, [0.2, 6, 1, 0.1]), flush=True
    )
