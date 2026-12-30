"""Larger tilts when the interior comparison selects a stationary point.

Run with Stationary.py, TiltTail.py and their dependencies in the same
directory, using python-flint 0.9.0 and assertions enabled.
"""

from collections import Counter
from TiltTail import Angles as CapAngles
from Stationary import Model, A, J, ctx, pi, hull

ctx.prec = 112
ctx.cap = 4


class Angles(CapAngles):
    def __init__(self, e, y, q, tau):
        z = Model(e, y, q, tau).five()
        self.z = z
        self.B = z.B
        self.y = y
        self.u = z.u
        self.T = z.B * z.k
        self.f = z.f
        self.D = pi / 2 - z.b
        self.M = pi / 2 - z.c
        self.H = pi / 2 - z.d
        self.K = z.a - z.i
        self.C = z.h - pi / 2
        self.A = z.a - pi / 2
        self.J = z.l - pi / 2
        self.gamma = z.gamma
        self.delta = z.de  # The difference Delta = delta - gamma.
        self.Y = ((self.D - self.M) / 2).tan()
        self.L = self.H - self.M
        self.d = z.dual()[0]
        self.j = (self.L / 2).tan() - self.d * (self.H - self.K).sin() / self.L.sin()
        self.X = self.Y - self.j

        # The offset of a side normal, using the two side equations.
        def offset(c, eta, d, f):
            return 2 * (z.x * c.sin() / ((d - eta) / 2).cos()).asin() - f

        dh = offset(z.c, z.b, z.d, self.f)
        da = 2 * z.i - dh
        dc = offset(z.l, z.a, z.h, da)
        self.S = self.support(self.f)
        self.SH = self.support(dh)
        self.SE = self.support(self.f - 2 * self.gamma)
        self.SA = self.support(da)
        self.SC = self.support(dc)
        self.transition = self.M + 2 * self.j.atan()
        self.last = 3 * self.u - pi + self.f
        self.J1 = self.J - A("2.3") * e
        self.M1 = self.M - A("2.1") * e


def test(e, y, q, tau):
    x = e * e
    if tau < 2 * (e * ((1 - 2 * y) / (2 * (1 - 2 * x * y))).sqrt()).asin():
        return "outside"
    m = Model(e, y, q, tau).five()
    if m.s < 0 or not m.F.contains(0) or m.de < 0:
        return "outside"
    v = Angles(e, y, q, tau)
    if not (0 < v.delta and 0 < v.gamma and v.delta + v.gamma < A(".5")):
        return 1
    if not (
        v.j > 0
        and v.X > 0
        and 0 < v.L < pi
        and 0 < v.D - v.M
        and v.D - v.M + v.delta < pi
        and v.L + v.delta + v.gamma < pi
    ):
        return 2
    if not (
        v.A < v.C < v.J1 < v.K < v.M1 < v.transition < v.last < v.D
        and v.M1 < v.H
        and v.H - v.K < pi
        and v.D - v.M1 < pi
        and v.K - v.A < pi
    ):
        return 3
    d = (
        2
        * ((v.J1 - v.A) / 2).sin()
        * ((v.C - v.A) / 2).sin()
        / ((v.J1 - v.C) / 2).cos()
        / (v.K - v.A).sin()
    )
    b = (v.H - v.M1) / 2
    A0 = (v.H - v.last) / 2
    if not 2 * A0.sin() * b.sin() > d * (v.H - v.K).sin() * ((v.last - v.M1) / 2).cos():
        return 4
    slope = v.cost(J([0, 1]))[1]
    jump = (
        2 * v.gamma * (1 - v.support(v.f - v.gamma))
        - 2
        * v.gamma.sin()
        * ((1 - v.S) * (v.L + v.gamma).sin() - v.SH * v.gamma.sin())
        / v.L.sin()
    )
    if not (slope > 0 and v.delta * slope / 2 + v.delta**3 / 12 > jump):
        return 5
    for i in range(4):
        r = v.delta * (i + A(".5 +/- .5")) / 4
        if not (v.guard(r) > 0 and 6 * v.cost(J([r, 1]))[3] < -1):
            return 6
    box = e, y, q, tau
    margin = Angles(*[l.mid() for l in box]).tail_margin()
    for i, t in enumerate(box):
        v = Angles(*[J([x, int(k == i)]) for k, x in enumerate(box)])
        margin += v.tail_margin()[1] * (t - t.mid())
    if not margin > 0:
        return 7
    return "done"


def run(f=test, w=(4, 4, 1, 3)):
    stack = [
        (
            0,
            [
                hull(".0837", ".1351"),
                hull(".19", ".25524"),
                hull(".05", ".30"),
                hull(".082", ".165"),
            ],
        )
    ]
    cnt = Counter()
    D = 0
    while stack:
        n, box = stack.pop()
        try:
            x = f(*box)
        except (ValueError, ZeroDivisionError):
            x = "arith"
        cnt[x] += 1
        D = max(n, D)

        if x in ("outside", "done"):
            continue
        assert n < 40, (x, box)
        k = max(range(4), key=lambda i: float(box[i].rad()) * w[i])
        a = box[k]
        m = a.mid()
        for d in (a.upper(), a.lower()):
            stack.append((n + 1, box[:k] + [m.union(d)] + box[k + 1 :]))
    print(
        "Leaves",
        cnt["outside"] + cnt["done"],
        "outside",
        cnt["outside"],
        "checked",
        cnt["done"],
        "depth",
        D,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    run()
