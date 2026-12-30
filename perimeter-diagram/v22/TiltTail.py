"""Comparison above the selected tilt on the face u=a.

Run with python-flint 0.9.0 and assertions enabled. Keep beside
CutChoice.py and Curve.py.
"""

from collections import Counter
from CutChoice import A, J, Model, ctx, hull, pi

ctx.prec = 96
ctx.cap = 4


class Angles:
    def __init__(self, e, y, q):
        z = Model(e, y, q).five()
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

    def one_point(self, j_angle, m_angle, theta):
        Z = ((j_angle - self.C) / 2).tan()
        Y = ((self.D - m_angle) / 2).tan()
        d = (
            2
            * ((j_angle - self.A) / 2).sin()
            * ((self.C - self.A) / 2).sin()
            / ((j_angle - self.C) / 2).cos()
            / (self.K - self.A).sin()
        )
        a = self.H - m_angle
        b = self.D - m_angle
        s = theta - m_angle
        j = (a / 2).tan() - d * (self.H - self.K).sin() / a.sin()
        X = Y - j
        ca = (
            -d * (self.K - self.A).cos()
            + (j_angle - self.A).sin()
            - Z * (j_angle - self.A).cos()
        )
        ch = -d * (self.H - self.K).cos() + a.sin() - j * a.cos()
        value = (
            m_angle
            - j_angle
            + Z
            + d
            + j
            + Z * self.SC
            + ca * self.SA
            + ch * self.SH
            + Y * self.S
            + X * self.S * ((b + s) / 2).cos() / ((b - s) / 2).cos()
        )
        return value, j, X

    def tail_margin(self):
        # Compare the final bound at theta_0 with the original optimum.
        value = self.one_point(self.J, self.M, self.M)[0]
        moved = self.one_point(self.J1, self.M1, self.transition)[0]
        return (
            value
            - moved
            + self.cost(self.delta)
            - self.X * (self.S - 1)
            + 2 * self.gamma * (self.support(self.f - self.gamma) - 1)
        )


def check(e, y, q):
    m = Model(e, y, q).five()
    # Necessary signs at the chosen tilt, including both boundaries.
    if m.s < 0 or m.F > 0 or (m.s > 0 and m.F < 0) or m.de < 0:
        return "outside"
    v = Angles(e, y, q)
    if not (0 < v.delta and 0 < v.gamma and v.delta + v.gamma < A(".5")):
        return "divide"
    if not (
        v.j > 0
        and v.X > 0
        and 0 < v.L < pi
        and 0 < v.D - v.M
        and v.D - v.M + v.delta < pi
        and v.L + v.delta + v.gamma < pi
    ):
        return "divide"

    slope = v.cost(J([0, 1]))[1]
    jump = 2 * v.gamma * (1 - v.support(v.f - v.gamma))
    jump -= (
        2
        * v.gamma.sin()
        * ((1 - v.S) * (v.L + v.gamma).sin() - v.SH * v.gamma.sin())
        / v.L.sin()
    )
    if not (slope > 0 and v.delta * slope / 2 + v.delta**3 / 12 > jump):
        return "divide"
    for i in range(4):
        r = v.delta * (i + A(".5 +/- .5")) / 4
        if not (v.guard(r) > 0 and 6 * v.cost(J([r, 1]))[3] < -1):
            return "divide"

    if not (
        v.A < v.C < v.J1 < v.K < v.M1 < v.transition < v.last < v.D
        and v.M1 < v.H
        and v.H - v.K < pi
        and v.D - v.M1 < pi
        and v.K - v.A < pi
    ):
        return "divide"
    _, j1, X1 = v.one_point(v.J1, v.M1, v.transition)
    if not (j1 > ((v.last - v.M1) / 2).tan() and X1 > 0):
        return "divide"

    if max(6 * e.rad(), 3 * y.rad(), q.rad()) > A(".01"):
        return "divide"
    box = (e, y, q)
    margin = Angles(e.mid(), y.mid(), q.mid()).tail_margin()
    for i, t in enumerate(box):
        direction = [J([x, int(k == i)]) for k, x in enumerate(box)]
        margin += Angles(*direction).tail_margin()[1] * (t - t.mid())
    return "accepted" if margin > 0 else "divide"


def run():
    initial = (hull(".0837", ".1351"), hull(".1", ".25524"), hull("0", ".30"))
    stack = [(initial, 0)]
    counts = Counter()
    depth = 0
    while stack:
        box, n = stack.pop()
        depth = max(depth, n)
        result = "divide" if n < 9 else check(*box)
        if result != "divide":
            counts[result] += 1
            continue
        assert n < 38, box
        k = max(range(3), key=lambda j: float(box[j].rad()) * (6, 3, 1)[j])
        x = box[k]
        for end in (x.lower(), x.upper()):
            part = x.mid().union(end)
            stack.append((box[:k] + (part,) + box[k + 1 :], n + 1))
    print("Leaves", sum(counts.values()), counts, "depth", depth)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    run()
