"""The stationary comparison at variable largest half-gap.

Run with python-flint 0.9.0 beside Beyond.py, CutChoice.py and Curve.py.
"""

from CutChoice import A, J, Model as Original, ctx, pi, hull, speed
from Beyond import shifts
from collections import Counter

ctx.prec = 112
ctx.cap = 2


class Model(Original):
    def __init__(self, e, y, q, tau):
        super().__init__(e, y, q)
        self.tau = tau
        self.u = pi / 2 - tau
        self.w = (pi / 2 + tau - q) / 2
        self.v = self.w + q

    def side(self, f):
        x = self.x
        a = f - self.tau
        u = self.u
        U = self.k * self.tau.cos()
        Cc = x + 2 * U * (
            self.y * self.tau.cos() + (f / 2).sin() / x * (self.tau - f / 2).sin()
        )
        cd = Cc.acos()
        Sc = cd.sin()
        d = (-a.sin() / (2 * U - a.cos())).atan() + (Sc / (self.B - Cc)).atan()
        c = d + cd
        U = d - a
        R = U.sin() / Sc
        S = (c - a).sin() / Sc
        T = (cd / 2).tan()
        L = 2 * (U / 2).sin() ** 2 + T * U.sin()
        return a, c, d, L, R, S, T


def direct(box, z, u, b):
    # Enclose V0 on F=0 by the mean value theorem for V0+factor*F.
    val = z.dual()[2]
    if val > 0:
        return True
    e, y, t, q = box
    e1, y1 = [
        Model(*arg).five() for arg in ((J([e, 1]), y, q, t), (e, J([y, 1]), q, t))
    ]
    d0 = Model(e.mid(), y.mid(), q.mid(), t.mid()).five()
    factor = -b.dual()[2][1].mid() / b.F[1].mid()
    a = d0.dual()[2] + factor * d0.F
    for x, v, c in [(e, e1, 1), (y, y1, 1), (t, u, -1), (q, b, 1)]:
        a += (v.dual()[2][1] + factor * v.F[1]) * (x - x.mid()) * c
    return a > 0


def angular(box):
    e, y, t, q = box
    x = e * e
    k = 1 - 2 * x * y
    if t < 2 * (e * ((1 - 2 * y) / (2 * k)).sqrt()).asin():
        return "outside"
    z = Model(e, y, q, t)
    U = z.k * t.cos()
    if not 0 < z.w or not z.v < pi / 2:
        return 2
    f, h = z.g(z.w)
    if not 0 < f < t or not h < z.B:
        return 3
    b, c, d, L, R, S, T = z.side(f)
    if not (
        0 < d < c < pi
        and 0 < c - d < pi / 2
        and 2 * U > b.cos()
        and -A(".4") < b < 0
        and d - b < pi
        and c - b < pi
        and d < A(".6")
    ):
        return 4
    g = f + 2 * z.i - 2 * (x * c.sin() / ((d - b) / 2).cos()).asin()
    a, l, j, _, _, _, _ = z.side(g)
    if not (
        0 < j < l < pi
        and 0 < l - j < pi / 2
        and 2 * U > a.cos()
        and -A(".4") < a < 0
        and j - a < pi
        and l - a < pi
        and j < A(".6")
    ):
        return 5
    z = z.five()
    if (
        not -A(".5") < z.de < A(".6")
        or not z.gamma.cos() > 0
        or not z.de.cos() > 1 / z.B
    ):
        return 6
    if z.s.contains(0) and not z.F > 0:
        D, J0, V0 = z.dual()
        if not D > 0 or not J0 > 0 or not V0 > 0:
            return 7
    return "ok"


def test(box):
    e, y, t, q = box
    x = e * e
    k = 1 - 2 * x * y
    if t < 2 * (e * ((1 - 2 * y) / (2 * k)).sqrt()).asin():
        return "outside"
    z = Model(e, y, q, t).five()
    if z.s < 0 or z.de < 0:
        return "outside"
    if z.F < 0:
        return "negative"
    if not (
        q > A(".05") and q < A(".3") and y > A(".19") and t < A(".165") and z.de > 0
    ):
        return 2
    K = z.a - z.i
    H = pi / 2 - z.d
    M = pi / 2 - z.c
    D = pi / 2 - z.b
    L = z.l - pi / 2
    C = z.h - pi / 2
    A0 = z.a - pi / 2
    om = q + z.f - z.gamma
    dt = z.de + z.gamma
    if not (-pi < A0 < C < L < K < 0 < M < H < D < pi + C and H < pi + A0):
        return 3
    if not (
        dt < A(".5")
        and 0 < H - om < pi
        and H - K < pi
        and D - om - z.gamma < pi
        and om - z.gamma - A0 < pi
    ):
        return 4
    u = Model(e, y, q, J([t, -1])).five()
    if not (u.F[1] > 0 and u.de[1] > 0 and u.s[1] < 0 and speed(z)[0] > 0):
        return 5
    if not u.dual()[0][0] > 0:
        return 6
    T, z1, z2, j, rho = shifts(u)
    if not j[0] > 0 or not rho[0] > 0:
        return 7
    for w in (z1, z2):
        if w[0] < 0:
            continue
        if not (w[0] < T[0] and (rho * w)[0] < j[0] and w[1] > T[1]):
            return 8
    if z.F.contains(0):
        b = Model(e, y, J([q, 1]), t).five()
        if not (b.F[1] < -A(".2") and b.s[1] > 0):
            return 9
        if z.s.contains(0):
            if not u.F[1] - u.s[1] * b.F[1] / b.s[1] > 0:
                return 10
        if not direct(box, z, u, b):
            return 11
        if z.sig.contains(0) and not u.sig[1] - u.F[1] * b.sig[1] / b.F[1] < 0:
            return 12
        if (
            not ((z.c - z.d) / 2).tan() - z.dual()[0] * (H - K).sin() / (H - M).sin()
            > 0
        ):
            return 13
    return "pass"


def run(check, weights):
    box = [
        hull(".0837", ".1351"),
        hull(".1", ".25524"),
        hull(".082", ".391"),
        hull(0, ".30"),
    ]
    stack = [(box, 0)]
    count = Counter()
    depth = 0
    while stack:
        box, d = stack.pop()
        depth = max(depth, d)
        try:
            status = check(box) if d >= 8 else 0
        except (ValueError, ZeroDivisionError):
            status = -1
        if isinstance(status, str):
            count[status] += 1
            continue
        assert d < 40, (status, box)
        k = max(range(4), key=lambda i: float(box[i].rad()) * weights[i])
        v = box[k]
        m = v.mid()
        stack.extend(
            (box[:k] + [m.union(x)] + box[k + 1 :], d + 1)
            for x in (v.upper(), v.lower())
        )
    print("Leaves", sum(count.values()), count, "depth", depth, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    run(angular, [4, 3, 2, 1])
    run(test, [3, 4, 4, 1])
