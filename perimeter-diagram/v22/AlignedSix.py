"""Regular coordinates for the aligned six-arc comparison on a diameter."""

# Independent of the other scripts. Requires python-flint 0.9.0 and assertions.
from flint import arb as A, arb_series as J, arb_mat, ctx

ctx.prec = 112
ctx.cap = 3
pi = A.pi()


# Analytic continuation of arcsin(z)/z and rigorous Taylor remainders.
def asinc(z):
    b = z if isinstance(z, A) else z[0]
    if abs(b) > A(".015"):
        return z.asin() / z
    if not abs(b) < A(".02"):
        raise ValueError("wide")
    r = A(1)
    for m in range(8, 0, -1):
        r = 1 + z * z * r * (2 * m - 1) ** 2 / (2 * m * (2 * m + 1))
    if isinstance(z, A):
        return r + A(0, "1e-30")
    return J(
        [
            r[0] + A(0, "1e-30"),
            r[1] + A(0, "3e-27") * z[1],
            r[2] + A(0, "3e-27") * z[2] + A(0, "2e-24") * z[1] * z[1],
        ]
    )


def full(e, p):
    x = e * e
    i = x.asin()
    zp = (pi - p) / 2
    lp = p + zp - 2 * i
    a0 = (p + zp - i).sin() * (lp.cos() + (p - zp).cos())
    D = (lp.sin() ** 2 + 2 * x * a0).sqrt()
    y = a0 / (D * (D + lp.sin()))
    k = 1 - 2 * x * y
    v = (
        4
        * y
        * (1 - x * y)
        * zp.sin()
        / ((1 - (k * zp.sin()) ** 2).sqrt() + k * zp.cos())
    )
    Pf = 2 * asinc(x) + v * asinc(x * v)
    return y, Pf


# Level 0 returns the balance equation, level 1 adds the opening slack.
# Higher levels include the perimeter, slope or full incidence data.
def geometry(e, y, V, level=0):
    x = e * e
    k = 1 - 2 * x * y
    ci = (1 - x * x).sqrt()
    st = ((1 - 2 * y) * (2 - x * (1 + 2 * y))).sqrt() / k
    ct = (1 - x) / k
    C = (1 - x * V**2).sqrt()
    Cg = (1 - 4 * x * x * x * V**2).sqrt()
    r = C + 2 * x * x * V**2 / (1 + Cg) - y
    w = ((r**2 - y**2) / k).sqrt()
    cw = (1 - x * x * w**2).sqrt()
    z = e * st * (y - x * w * w) + ct * w * cw
    py = ct * (y - x * w * w) - e * st * w * cw
    L = k * st + 2 * e * z
    cd = (1 - x * L**2).sqrt()
    LA = 2 * e * ci * cd - (1 - 2 * x * x) * L

    def side(l):
        ch = (1 - x * l * l).sqrt()
        D = 1 - (1 - x) * l * l / (1 + ch)
        N = (1 - D * D).sqrt()
        Y = 2 - 2 * x - ch
        K = 1 - 4 * x * D + 4 * x * x
        sc = (-(D - 2 * x) * e * l + N * Y) / K
        cc = ((D - 2 * x) * Y + N * e * l) / K
        u = 2 * e * sc - l
        ca = Y + 2 * x * cc
        X = (ca + cc) / (1 + D)
        T = (e * u + sc) / (1 + D)
        dual = T * (u - l) + 2 * X * e * (l * l / (1 + ch) - 1 + cc)
        return sc, cc, u, ca, X, T, dual, D

    sm, cm, b, cb, Xm, Tm, Dm, Cm = side(L)
    sp, cp, dp, cdp, Xp, Tp, Dp, Cp = side(LA)
    m = 2 * V * (Cg + 2 * x * C) / (C + Cg)
    co = (cd * z - e * L * py) / r
    G = Dp - Dm - m * co
    if level == 0:
        return G
    q = (py / z).atan()
    M = cm.asin()
    del0 = (e * V).asin()
    s2 = M - q - del0
    if level == 1:
        return G, s2
    slope = m * (e + z / r / st)
    if level == 2:
        return G, s2, slope, q
    am = sm / ((1 + cb * cd + x * b * L) / 2).sqrt()
    aa = sp / ((1 + cdp * (1 - x * LA**2).sqrt() + x * dp * LA) / 2).sqrt()
    P = (
        am * asinc(x * am)
        + aa * asinc(x * aa)
        + M
        + cp.asin()
        + 2 * e * V * asinc(2 * x * e * V)
        - 2 * del0
    )
    if level == 3:
        return G, s2, P, slope, q
    i = x.asin()
    d = (e * L).asin()
    Yx = sm - z
    Yy = py - cm
    Ax = (d - i).cos() - z
    Ay = py + (d - i).sin()
    Wu = 2 * (Tm * z + Xm * py - Tp * Ax - Xp * Ay)
    margin = Dp / ci * (M + d - i).sin() - (Dp - Dm) * (M - q).sin() / co
    return locals()


I = lambda u, v: A(u).union(A(v))


def cut(x):
    m = x.mid()
    return x.lower().union(m), m.union(x.upper())


def grid(x, a, b):
    h = (A(b) - A(a)) / x
    return [A(a) + h * (i + A(".5 +/- .5")) for i in range(x)]


def locate(e, y):
    v = A(4)
    for _ in range(5):
        G = geometry(e, y, J([v, 1]))
        v = (v - G[0] / G[1]).mid()
    return v


def cover(f, e, y, d=0):
    ans = f(e, y)
    if ans == "ok":
        return 1, d
    if d > 25:
        raise ValueError(ans, e, y)
    if e.rad() * 3 > y.rad():
        return both(cover(f, a, y, d + 1) for a in cut(e))
    return both(cover(f, e, a, d + 1) for a in cut(y))


def both(arr):
    a, b = arr
    return a[0] + b[0], max(a[1], b[1])


def test(f, n=16, m=32):
    count = dep = 0
    for e in grid(n, 0, ".084"):
        for y in grid(m, 0, ".267"):
            k, l = cover(f, e, y)
            count += k
            dep = max(dep, l)
    print(f.__name__, count, dep, flush=True)


# At fixed e,y use only the specified interval of the normalized cut.
def wide(e, y, v, d=0):
    try:
        j = geometry(e, y, J([v, 1]))
        if j[0].is_finite() and j[1] < -A(".4"):
            return True
    except ValueError:
        pass
    if d >= 4:
        return False
    return all(wide(e, y, z, d + 1) for z in cut(v))


def initial(e, y):
    if (
        geometry(e, y, A("4.5") - 11 * y) > 0
        and geometry(e, y, A("6.5") - 13 * y) < 0
        and wide(e, y, (A("4.5") - 11 * y).union(A("6.5") - 13 * y))
    ):
        return "ok"
    return ""


# Once strict decrease in V is established, enclose the root by a mean value bound.
def base(e, y):
    b = locate(e.mid(), y.mid())
    g = geometry(e, y, b)
    if not g.is_finite() or not A("4.5") - 11 * y < b < A("6.5") - 13 * y:
        return
    V = (
        (A("4.5") - 11 * y)
        .union(A("6.5") - 13 * y)
        .intersection(b + A(0, abs(g) / A(".4")))
    )
    try:
        gy = geometry(e, J([y, 1]), b)
        ge = geometry(J([e, 1]), y, b)
        g0 = (
            geometry(e.mid(), y.mid(), b)
            + gy[1] * (y - y.mid())
            + ge[1] * (e - e.mid())
        )
        if g0.is_finite():
            V = V.intersection(b + A(0, abs(g0) / A(".4")))
        gd = geometry(e, y, J([V, 1]))[1]
        if gd < 0:
            V = V.intersection(b - g0 / gd)
    except ValueError:
        return
    return V


def profile(e, y):
    v = base(e, y)
    if v is None:
        return
    try:
        g = geometry(e, y, J([v, 1]), 2)
        if not g[0][1] < 0:
            return
        h = geometry(e, J([y, 1]), v, 2)
        v_y = -h[0][1] / g[0][1]
        s_y = h[1][1] + g[1][1] * v_y
        p_yy = h[2][1] + g[2][1] * v_y
    except ValueError:
        return
    if not s_y > A(".2"):
        return "sy"
    if not p_yy < -3:
        return "pyy"
    return "ok"


# Test the two nearly equal angular gaps without losing the first order zeros.
def signs(e, y, a, V):
    v = geometry(e, y, V, 4)
    x, ci, k, w, cw, st, ct, cd, L, LA = map(
        v.get, ["x", "ci", "k", "w", "cw", "st", "ct", "cd", "L", "LA"]
    )
    z, r, C, Cg = map(v.get, ["z", "r", "C", "Cg"])
    sm, Dp, Dm, co, Cm, Cp = map(v.get, ["sm", "Dp", "Dm", "co", "Cm", "Cp"])
    py = ct * (1 - a * e * w * w) - a * st * w * cw
    SK = a * L * ci - a * e * cd
    CK = cd * ci + x * e * L

    # cm/y, cp/y
    def height(Y, l, D):
        return (
            (2 * (1 - x) * Y - a * e) * (1 - x - 2 * x * y * Y)
            + (1 - D * D).sqrt() * a * l
        ) / (1 - 4 * x * D + 4 * x * x)

    cm = height(py, L, Cm)
    cp = height(py + SK, LA, Cp)
    one = 1 + a * e * V * V / (1 + C) - 2 * a * e * x * V * V / (1 + Cg)
    onez = (1 + r) * one + y * py**2
    Ay = onez - y * SK**2
    Yy = onez - y * cm**2
    # s1-s2 and margin, after division by y
    U = py * CK + z * SK
    B = cm * z - sm * py
    S = U - B
    F = Dp * co * (cm * CK + sm * SK) * r - ci * (Dp - Dm) * B
    return v, S, F, py, SK, cm, cp, Ay, Yy


# Physical region e=ay. Vary y at fixed a,V for the end near zero.
def check(a, y):
    e = a * y
    if e > A(".084"):
        return "ok"
    V = (A("4.5") - 11 * y).union(A("6.5") - 13 * y)
    v, S, F, py, SK, cm, cp, Ay, Yy = signs(e, y, a, V)
    if not (py > 0 and cm > 0 and cp > SK and cp > 0 and Ay > 0 and Yy > 0):
        return "axes"
    if not v["q"] < A(".43") or not v["del0"] < A(".45") or not e * v["st"] < A(".13"):
        return "q"
    if not (v["z"] > 0 and v["co"] > 0 and v["Wu"] > 0 and v["Dp"] > 0):
        return "sign"
    if not (v["L"] > 0 and v["LA"] < 0 and v["b"] < 0 and v["dp"] > 0):
        return "side"
    if not (v["d"] < A(".2") and e * v["dp"] < A(".19") and abs(e * v["b"]) < A(".19")):
        return "side2"
    if not (v["am"] > 0 and v["aa"] > 0 and v["am"] + v["aa"] > A("1.2")):
        return "arc"
    if not (abs(v["Ay"]) < A(".4") and abs(v["Yy"]) < A(".4")):
        return "ord"
    if not (
        v["Ax"] ** 2 + v["Ay"] ** 2 < (1 - y) ** 2
        and v["Yx"] ** 2 + v["Yy"] ** 2 < (1 - y) ** 2
    ):
        return "radial"
    if not (v["M"] < A(".7") and v["cp"] < A(".7") and v["sm"] > 0 and v["sp"] > 0):
        return "angles"
    if not (py / v["r"] > 2 * e * a * e * V):
        return "q-gamma"
    if not (v["cb"] > 0 and v["cdp"] > 0 and abs(v["Cm"]) < 1 and abs(v["Cp"]) < 1):
        return "branches"
    if S > 0 and F > 0:
        return "ok"
    # first derivatives on the ray at fixed V.
    try:
        if y < A(".04"):
            z = J([A(0).union(y), 1])
            _, R, W, *_ = signs(z * a, z, a, V)
            if R[1] > 0 and W[1] > 0:
                return "ok"
        vnew = base(e, y)
        if vnew is None:
            return "V"
        c1, c2, c3 = a.mid(), y.mid(), vnew.mid()
        _, S, F, *_ = signs(c1 * c2, c2, c1, c3)
        for i, d in enumerate([a - c1, y - c2, vnew - c3]):
            s, v1, v2 = [J([f, int(i == l)]) for l, f in enumerate([a, y, vnew])]
            _, R, W, *_ = signs(s * v1, v1, s, v2)
            S += d * R[1]
            F += d * W[1]
        if y > 0 and S > 0 and F > 0:
            return "ok"
    except ValueError:
        return "division"
    return "other"


def go(a, y, d=0):
    try:
        ok = check(a, y)
    except ValueError:
        ok = "wide"
    if ok == "ok":
        return 1, d
    if d > 22:
        raise ValueError(ok, a, y)
    if a.rad() / 2 > y.rad():
        return both(go(b, y, d + 1) for b in cut(a))
    return both(go(a, b, d + 1) for b in cut(y))


def testfull(e, p):
    try:
        w = J([p, 1])
        y, P = full(e, w)
        if y[1] < -A(".15") and P[2] - (P[1] / y[1]) * y[2] > 0:
            return "ok"
    except ValueError:
        pass


def low(e):
    p = pi / 2 - 3 * e
    y, Pf = full(e, p)
    b = base(e, y)
    if b is None:
        return False
    try:
        x = J([e, 1])
        p = pi / 2 - 3 * x
        z, P0 = full(x, p)
        h = geometry(x, z, b, 3)
        g = geometry(e, y, J([b, 1]), 3)
        v = -h[0][1] / g[0][1]
        dP = h[2][1] + v * g[2][1] - P0[1]
        ds = h[1][1] + v * g[1][1]
        if e < A(".01") and y < A(".205"):
            return dP > 0 and ds < 0 and z[1] > A("2.3")
        return h[1][0] < 0 and h[2][0] > Pf and y > A("2.3") * e and y < A(".205")
    except ValueError:
        return False


def below(e, d=0):
    if low(e):
        return 1, d
    if d > 18:
        raise ValueError("negative", e)
    return both(below(j, d + 1) for j in cut(e))


def system(kind, e, p, V):
    if kind == 0:
        G, s = geometry(e, p, V, 1)
        return G, s, p
    y, Pf = full(e, p)
    G, s, P, slope, q = geometry(e, y, V, 3)
    return G, P - Pf, y, q, s


def jets(kind, pt):
    j = [
        system(kind, *[J([q, int(i == l)]) for l, q in enumerate(pt)]) for i in range(3)
    ]
    A = arb_mat([[j[i][k][1] for i in (1, 2)] for k in (0, 1)])
    b = arb_mat([[j[0][k][1]] for k in (0, 1)])
    f = arb_mat([[j[0][k][0]] for k in (0, 1)])
    return A, b, f


def predict(kind, e, old, n=4):
    r = list(old)
    for _ in range(n):
        j, b, f = jets(kind, [e] + r)
        d = j.inv() * f
        r = [(r[l] - d[l, 0]).mid() for l in range(2)]
    return r


# Parameterwise contraction in two coordinates followed by implicit differentiation.
def isolate(kind, e, mid, rad):
    xi = [x + A(0, r) for x, r in zip(mid, rad)]
    j, b, _ = jets(kind, [e] + xi)
    h = arb_mat([[j[i, l].mid() for l in range(2)] for i in range(2)]).inv()
    r = arb_mat([[1, 0], [0, 1]]) - h * j
    f = arb_mat([[t] for t in system(kind, e.mid(), *mid)[:2]])
    c = h * f
    d = h * b
    for i in range(2):
        err = (
            abs(c[i, 0])
            + e.rad() * abs(d[i, 0])
            + sum(abs(r[i, l]) * rad[l] for l in range(2))
        )
        if not err < rad[i]:
            raise ValueError("contraction", kind, e, i, err / rad[i])
    if kind == 1:
        # stationary length so derivative with V at fixed (e,p) vanishes
        j[1, 1] = 0
        yJet, PF = full(e, J([xi[0], 1]))
        slope = geometry(e, yJet[0], xi[1], 3)[3]
        j[1, 0] = slope * yJet[1] - PF[1]
    inv = j.inv()
    v = -(inv * b)
    X = J([e, 1])
    w = [J([xi[i], v[i, 0]]) for i in range(2)]
    F = system(kind, X, *w)
    v2 = -(inv * arb_mat([[G[2]] for G in F[:2]]))
    w = [J([xi[i], v[i, 0], v2[i, 0]]) for i in range(2)]
    R = system(kind, X, *w)
    y = R[2]
    V = xi[1]
    assert A("4.5") - 11 * y[0] < V < A("6.5") - 13 * y[0]
    if kind == 0:
        assert y[1] > 1 and y[0] < A(".26")
        if e.contains(0):
            assert abs(mid[0]) < rad[0] and abs(mid[1] - A(32).sqrt()) < rad[1]
        else:
            assert y[0] > 0
    else:
        assert A("1.15") < xi[0] < A("1.19") and xi[0] < pi / 2 - 3 * e
        assert A(".255") < y[0] < A(".265")
        assert y[1] < 0 and w[0][1] > 0 and R[3][1] < 0 and R[4][1] < 0
    return xi, y, v, v2


def strong(e):
    if e > A(".065"):
        u = [A("2.4"), 30]
    elif e > A(".045"):
        u = [3, 40]
    elif e > A(".02"):
        u = [5, 60]
    else:
        u = [7, 105]
    return (u, [A(".7"), 7])


def at(e, kind, rad=None):
    guess = (
        [e.mid() * A("5.657") / (1 + 10 * e.mid()), 4]
        if kind == 0
        else [A("1.17"), A("2.37")]
    )
    old = predict(kind, e.mid(), guess, 5)
    rr = rad or [A(n) * e.rad() for n in strong(e)[kind]]
    return isolate(kind, e, old, rr)


def botharms(e):
    l, a, v, r = at(e, 0)
    h, b, V, R = at(e, 1)
    z = b - a
    H = 2 * z[0] + e * (1 - e * e) * z[1]
    H1 = 3 * z[1] + 2 * e * z[2]
    return l, h, a, b, H, H1


# At any zero of the derivative of the physical width its derivative must be negative.
def rec(e, d=0):
    try:
        l, h, a, b, H, H1 = botharms(e)
        if e < A(".052") and H > 0:
            return 1, d
        if e > A(".054") and H < 0:
            return 1, d
        if H1 < 0:
            return 1, d
        if d >= 21:
            raise RuntimeError(e, H1)
    except (AssertionError, ValueError, ZeroDivisionError) as x:
        if d >= 21:
            raise RuntimeError(e, x)
    return both(rec(t, d + 1) for t in cut(e))


def fourth():
    # Convert the published intervals for the fourth opening to this chart.
    t = I(".496471981302756540772351", ".496471981302756540772352")
    R = I(".501727096442198723785905", ".501727096442198723785906")
    q = I(".273219485853927793514752", ".273219485853927793514753")
    p = I("1.185441424728627165458818", "1.185441424728627165458819")
    x = (A(".5") - t) / (1 - t)
    e = x.sqrt()
    y = (1 - t - R) / (1 - 2 * t)
    k = R / (1 - t)
    tau = ((1 - x) / k).acos()
    w = (pi / 2 + tau - q) / 2
    g = w - (k * w.sin()).asin()
    b = g - tau
    cd = 2 * (-(b / 2).sin() * (1 - x).sqrt() / e).asin()
    d = (-b.sin() / (1 - 2 * x + 2 * (b / 2).sin() ** 2)).atan() + (
        2 * x * cd.sin() / (1 - 2 * x * cd.cos())
    ).atan()
    gap = pi / 2 - d - cd - q - g
    gamma = (2 * x * gap.sin() / (1 - 2 * x * gap.cos())).atan()
    V = (gap + gamma).sin() / e
    assert A(".0837") < e < A(".084") and A(".255") < y < A(".265")
    assert A("1.15") < p < A("1.19") and A("2.51") < V < A("2.52")
    assert A("4.5") - 11 * y < V < A("6.5") - 13 * y and y > 2 * e
    assert tau < d < tau + A(".02") and abs(b) < A(".1") and abs(d) < A(".13")
    # Check the conditions for local optimality of the full contact.
    k = I(".996", 1)
    p = I("1.15", "1.19")
    w = (pi - p) / 2

    def factor(a):
        v = (1 - (k * a.sin()) ** 2).sqrt()
        return v * (v + k * a.cos())

    assert factor(p) / factor(w) > A(".408") and (k * w.sin()).asin() > A(".94")
    assert A("1.19") - (A(".996") * A("1.19").sin()).asin() < A(".024")
    for e in grid(128, 0, ".084"):
        assert full(e, pi / 3)[0] > A(".28") and full(e, A("1.15"))[0] < A(".267")
    print("Fourth opening and first contact checked")


def peak():
    l = A(".0526500273803231315203")
    h = A(".0526500273803231315205")
    assert botharms(l + A(0, "1e-25"))[4] > 0
    assert botharms(h + A(0, "1e-25"))[4] < 0
    e = l.union(h)
    _, _, a, b, _, _ = botharms(e)
    x = e * e
    t = (A(".5") - x) / (1 - x)
    R = x * (b[0] - a[0]) / (1 - x)
    assert A(".49861013456616385741") < t < A(".49861013456616385742")
    assert A(".00018470727070936536") < R < A(".00018470727070936537")
    print("Peak", t, R)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    fourth()
    peak()
    test(initial, 8, 16)
    test(profile, 8, 16)
    print("Shape", go(I(0, ".44"), I(0, ".267")))
    print("Full", cover(testfull, I(0, ".084"), I("1.15", pi / 2)))
    print("Comparison", below(I(0, ".084")))
    for k in range(12):
        print("Branches", k, rec(I(A(".007") * k, A(".007") * (k + 1))), flush=True)
