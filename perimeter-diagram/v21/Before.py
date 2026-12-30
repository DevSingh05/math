"""Unrestricted comparison from the four-arc tie to the one-unit radius.

Use with Cap.py, Meridian.py and Late.py and their dependencies.
Run with python-flint 0.9.0 and assertions enabled.
"""

from collections import Counter
from flint import arb as A, arb_series as J, ctx
from Gain import full, start
from Meridian import check, fields, hull
from Late import shape, shrink, Ftest
from Cap import geometry

ctx.prec = 112
ctx.cap = 2
pi = A.pi()


def cap(e, y):
    return 2 * (e * ((1 - 2 * y) / (2 * (1 - 2 * e * e * y))).sqrt()).asin()


def scalar(e, y, t, q):
    x = e * e
    k = 1 - 2 * x * y
    B = 1 / (2 * x)
    z = (pi / 2 + t) / 2
    v, w = z + q / 2, z - q / 2

    def g(v):
        s, c = v.sin(), v.cos()
        H = (1 - (k * s) ** 2).sqrt()
        return (4 * x * y * (1 - x * y) * s / (H + k * c)).asin()

    fp, fm = g(v), g(w)
    a = fp - t
    f = (fp + fm) / 2
    chi = (B * f.sin()).asin()
    i = x.asin()
    # Merger equation of Section 47.
    G = q + t + i - chi - fp - (fp - fm) / 2
    U = k * t.cos()
    W = x + 2 * U * (y * t.cos() + (fp / 2).sin() / x * (t - fp / 2).sin())
    j = W.acos()
    d = (-a.sin() / (2 * U - a.cos())).atan() + (j.sin() / (B - W)).atan()
    Lp = 2 * ((d - a) / 2).sin() ** 2 + (j / 2).tan() * (d - a).sin()
    D0 = pi / 2 - i
    L = D0 - 2 * chi
    de = chi - f
    b = 2 * (w - fm) - de
    m = 2 * (f.sin() + (de / 2).tan() * f.cos())
    xi = ((b / 2).tan() - (L / 2).tan()) * L.sin() + Lp - m * (D0 - chi).sin()
    # This second function represents the projected derivative on G=0.
    C = m * L.sin() * ((fp - fm) / 2).sin() * (b + de).sin() - xi * fm.sin() * b.sin()
    return G, C


def face(e, y, q):
    return scalar(e, y, cap(e, y), q)


def tie(e, p, q):
    y, P = full(e, p)
    return (*face(e, y, q), geometry(e, y, q, 3) - P)


def partial(fn, row, i):
    return [v[1] for v in fn(*(J([z, int(j == i)]) for j, z in enumerate(row)))]


def upper(*row):
    e, y, t, q = row
    if t < cap(e, y):
        return "out"
    a, b = scalar(*row)
    if not a.contains(0) or b < 0:
        return "out"
    h, k = partial(scalar, row, 3)
    l, m = partial(scalar, row, 2)
    if h > 0 and k * l > m * h and q > A(".05"):
        return "ok"


def edge(*row):
    a, b = face(*row)
    if not a.contains(0) or not b.contains(0):
        return "out"
    h, k = partial(face, row, 2)
    l, m = partial(face, row, 1)
    if h > 0 and k * l < m * h and row[1] > A(".21"):
        return "ok"


def depth(*row):
    e, p, q = row
    y, P = full(e, p)
    if y < A(".21") or y > A(".256"):
        return "out"
    if any(not x.contains(0) for x in tie(*row)):
        return "out"
    ap, bp, cp = partial(tie, row, 1)
    aq, bq, cq = partial(tie, row, 2)
    ae, be, ce = partial(tie, row, 0)
    # Differentiate the projected slope on G=0 and P_m=P_f.
    d = aq * cp - ap * cq
    if (
        d > 0
        and aq > 0
        and (be * aq - ae * bq) * d < (bp * aq - ap * bq) * (ce * aq - ae * cq)
    ):
        return "ok"


def visit(f, box, weights, cap=36, start=7):
    cnt = Counter()
    top = 0
    todo = [(0, box)]
    while todo:
        n, row = todo.pop()
        r = None
        if n >= start:
            try:
                r = f(*row)
            except (ValueError, ZeroDivisionError):
                pass
        if r in ("out", "ok", "outside", "checked", "above", "root", "cap", "yes"):
            cnt[r] += 1
            top = max(top, n)
            continue
        assert n < cap, (n, row, r)
        i = max(range(len(row)), key=lambda j: float(row[j].rad()) * weights[j])
        z = row[i]
        m = z.mid()
        todo.extend(
            (n + 1, row[:i] + [m.union(a)] + row[i + 1 :])
            for a in [z.lower(), z.upper()]
        )
    print(f.__name__, sum(cnt.values()), top, cnt, flush=True)


def end():
    assert (A(".5") - A(".490707758897721815419980")) / (
        1 - A(".490707758897721815419980")
    ) > A(".135") ** 2
    assert (A(".5") - A(".482")) / (1 - A(".482")) < A(".187") ** 2
    assert pi / 2 - A("1.18") < A(".391")
    assert 2 * (A(".135") * ((1 - 2 * A(".256")) / 2).sqrt()).asin() > A(".13")
    for i in range(512):
        e = A(".135") + A(".052") * (i + A(".5 +/- .5")) / 512
        assert full(e, A("1.18"))[0] > A(".256")
        a = start(e)
        assert a < A("1.42")
        y0 = full(e, a)[0]
        assert y0 > A(".14")
        assert e * e * (A(".256") - y0) / (1 - e * e) < A(".00254")
        assert face(e, A(".256"), A(".22"))[0] > 0
    print("end", flush=True)


def lower(e, y, t, q):
    row = [e, y, t, q]
    result = check(row)
    if result != "checked":
        return result
    sides = fields(e, y, t, q)[9:11]
    if all(data[6] < 0 for data in sides):
        return "checked"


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
            (A(".22") + A(".90") * tau, A("1.66") * tau),
        ]
    ):
        gap, j, x = Ftest(s, dj, dm, a)
        end = 2 * j.atan() - dm
        vals.extend([s.J - dj - s.C, s.M - dm - s.K, a + dm, end - a, x, j, base + gap])
        a = end - (A(".012") if i == 1 else A(0))
    vals.append(s.M + a - s.last)
    # Left cone value at M in Section 59.
    m = 2 * (s.gamma.sin() + (s.delta / 2).tan() * s.gamma.cos())
    left = s.d * (s.M - s.K).sin() - m * (s.delta + s.gamma).sin()
    vals.append(left)
    return vals


def higher(e, y, tau):
    x = e * e
    k = 1 - 2 * x * y
    if tau < 2 * (e * ((1 - 2 * y) / (2 * k)).sqrt()).asin():
        return "cap"
    # The two interval Newton steps are those of Section 59.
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
        v.D - v.M + A("1.66") * tau < pi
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
    if not vals[-1] > 0:
        return 11
    if not (vals[2] > 0 or vals[1] > 0):
        return 12
    for i, a in enumerate(vals[:-1]):
        if i in [1, 2]:
            continue
        if i == 13 and not a > A(".012"):
            return 13
        if not a > 0:
            return 20 + i
    return "yes"


def run():
    end()
    E = hull(".135", ".187")
    Y = hull(".14", ".256")
    T = hull(".13", ".391")
    Q = hull(0, ".22")
    P = hull("1.18", "1.42")
    visit(upper, [E, Y, T, Q], [4, 3, 2, 1])
    visit(edge, [E, Y, Q], [3, 3, 1])
    visit(depth, [E, P, Q], [4, 2, 1])
    visit(lower, [E, Y, T, Q], [4, 2, 1, 0.8], start=8)
    ctx.cap = 4
    visit(higher, [E, Y, T], [3, 3, 1], start=8, cap=40)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    run()
