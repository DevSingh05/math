"""Uniform quadratic loss on the diameter chord.

Use python-flint 0.9.0 with TiltTail.py, CutChoice.py and Curve.py.
"""

from TiltTail import A, J, Model, Angles, ctx, hull
from CutChoice import rec

ctx.prec = 120
ctx.cap = 2
c = A(".003")


def penalty(e, y, q):
    m = Model(e, y, q).five()
    if m.s < 0 or m.F > 0 or (m.s > 0 and m.F < 0) or m.de < 0:
        return 1
    if m.F.contains(0) and not Model(e, y, q / 2).low().m > 0:
        return 2
    v = Angles(e, y, q)
    if not (0 < v.delta and 0 < v.gamma and v.delta + v.gamma < A(".5")):
        return 3
    slope = v.cost(J([0, 1]))[1]
    if not slope > 0:
        return 4
    jump = 2 * v.gamma * (1 - v.support(v.f - v.gamma))
    jump -= (
        2
        * v.gamma.sin()
        * ((1 - v.S) * (v.L + v.gamma).sin() - v.SH * v.gamma.sin())
        / v.L.sin()
    )
    gap = v.delta * slope / 2 + v.delta**3 / 12 - jump
    s = v.transition - v.M
    inc = v.X * v.S * (v.D - v.M).sin() / 2
    if not gap > c * v.delta**2 or not gap + inc * s > c * (v.delta + s) ** 2:
        return 5
    if not slope / 2 + v.delta**2 / 12 > c * v.delta:
        return 6
    if max(6 * e.rad(), 3 * y.rad(), q.rad()) > A(".01"):
        return 7
    box = e, y, q
    margin = Angles(e.mid(), y.mid(), q.mid()).tail_margin()
    for i, t in enumerate(box):
        u = [J([x, int(k == i)]) for k, x in enumerate(box)]
        margin += Angles(*u).tail_margin()[1] * (t - t.mid())
    if not margin > c * (3 * v.u - A.pi() - q) ** 2:
        return 8
    return 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print(
        "Tilt penalty",
        rec(
            [hull(".0837", ".1351"), hull(".1", ".25524"), hull("0", ".30")],
            penalty,
            [6, 3, 1],
        ),
    )
