"""Extending the low-tilt comparison by moving two paired atoms.

Use python-flint 0.9.0 with assertions enabled.
Keep beside CutChoice.py, Cap.py, Gain.py and Curve.py.
"""

from CutChoice import Model, A, J, ctx, hull, rec
import Cap

ctx.prec = 112
ctx.cap = 3


def signs(e, y, q):
    z = Model(e, y, q).low(True)
    if z.m < 0 or (z.rD > 0 and z.rE > 0):
        return 1
    if not y > A(".19"):
        return 2
    w = Model(e, y, J([q, 1])).low(True)
    if not z.rD > 0 and not w.rD[1] < 0:
        return 3
    if not z.rE > 0 and not w.rE[1] > 0:
        return 4
    return 1


def third(e, y, q):
    z = Model(e, y, J([q, 1])).five()
    if not 2 * z.F[2] > A("1.8"):
        return 2
    return 1


def base(e, y, unused):
    q0 = Cap.solve(e, y)
    if not A(0) < q0 < A(".22"):
        return 2
    Q = hull("0", ".22")
    D = Cap.geometry(e, y, Q, 0)[1]
    if not D > 0:
        return 2
    q = q0 - Cap.geometry(e, y, q0, 0)[0] / D
    if not 0 < q < A(".22"):
        return 3
    low = Model(e, y, q).low(True)
    if low.rD > 0:
        return 1
    # Enclose the exact merger at the center as well.
    qc = q0 - Cap.geometry(e.mid(), y.mid(), q0, 0)[0] / D
    z0 = Model(e.mid(), y.mid(), qc)
    dot = Model(e, y, J([q, 1])).low(True)
    if not dot.m[1] < 0:
        return 3
    # Mean-value enclosures on the implicit merger surface.
    d = -z0.low(True).rD
    h = z0.five().F
    hq = dot.five().F[1]
    for a, b, l in [(J([e, 1]), y, e - e.mid()), (e, J([y, 1]), y - y.mid())]:
        z = Model(a, b, q).low(True)
        Q = -z.m[1] / dot.m[1]
        h += (z.five().F[1] + hq * Q) * l
        d -= (z.rD[1] + dot.rD[1] * Q) * l
    if d < 0:
        return 1
    slope = -hq
    if not h > 0 or not slope > 0:
        return 4
    if not q + h / slope < A(".3") or not Model(e, y, q + h / slope).five().de > 0:
        return 5
    rhs = h * h * (1 / (2 * slope) + A(".3") * h / slope**3)
    u = low.chi
    v = Model(e, y, A(0)).low().chi

    def j(x):
        return (x.sin() / low.B).asin()

    T = ((u - j(u)) / 2).tan()
    T0 = ((v - j(v)) / 2).tan()
    r = v.cos() / j(v).cos()
    d = d.max(A(0))
    if not T0 > d * r:
        return 6
    a = 2 * d * r / (1 + T0 * (T0 - d * r))
    if not a < 2 * T:
        return 7
    if not a * a * (T - a / 6) < A(".97") * rhs:
        return 8
    return 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    t = A(".496471981302756540772351 +/- 1.01e-24")
    R = A(".501727096442198723785905 +/- 1.01e-24")
    assert (1 - t - R) / (1 - 2 * t) < A(".25524")
    E = hull(".0837", ".1351")
    print(
        "Defect signs", rec([E, hull(".1", ".256"), hull("0", ".22")], signs, [4, 2, 1])
    )
    print(
        "Third derivative",
        rec([E, hull(".19", ".256"), hull("0", ".30")], third, [3, 2, 1]),
    )
    print("Comparison", rec([E, hull(".19", ".25524"), A(0)], base, [1, 1, 1]))
