"""Paired masses of the fixed-angle certificates.

Use with Meridian.py, StationaryTail.py, Beyond.py, Late.py and their
earlier dependencies, including python-flint 0.9.0. Keep assertions on.
"""

from StationaryTail import A, Angles, pi, hull, ctx
from Meridian import fields
from Beyond import shifts
from Late import shrink, shape

ctx.prec = 112
ctx.cap = 2
goal = A("1.54")


def check2(e, y, t, q):
    # The two-cut family, allowing the correction from Section 51.
    F, _, _, _, T, chi, _, _, _, aa, bb, f, h = fields(e, y, t, q)
    if F > 0:
        return "out"
    d = aa[6].max(bb[6]).max(A(0))
    r = chi.cos() / ((f + h) / 2).cos()
    weight = (
        pi
        - 2 * chi
        - aa[2]
        - bb[2]
        + (aa[5] / 2).tan()
        + (bb[5] / 2).tan()
        + 2 * chi.tan()
    )
    loss = 2 * d * (1 - r + 2 * r * T**2)
    if weight - loss > goal:
        return "ok"
    return 1


def one(v, dJ, dM):
    # Singleton tests count each paired width once.
    JJ = v.J - dJ
    MM = v.M - dM
    Z = ((JJ - v.C) / 2).tan()
    d = (
        2
        * ((JJ - v.A) / 2).sin()
        * ((v.C - v.A) / 2).sin()
        / ((JJ - v.C) / 2).cos()
        / (v.K - v.A).sin()
    )
    L = v.H - MM
    j = (L / 2).tan() - d * (v.H - v.K).sin() / L.sin()
    return MM - JJ + Z + d + j


def rot(v):
    # Bound the mass for the entire continuous rotation by the value
    # for the algebraic singleton with the original directions.
    Z = ((v.J - v.C) / 2).tan()
    base = v.M - v.J + Z + v.d + v.j
    a = v.delta + v.gamma
    if not 0 < v.L < pi / 2 or not 0 < a < A(".5") or not 0 < v.gamma < A(".1"):
        return False
    if not 2 * v.L + a < pi:
        return False
    return base - v.gamma**3 / 3 - a * v.gamma**2 / 2 > goal


def checkM(e, y, t):
    # Enclose the merger equation by the two-step angular test of Late.py.
    q = shrink(e, y, t)
    if q is None:
        return "out"
    v = shape(e, y, t, q)
    for dJ, dM in [
        (A(".045"), A("1.14") * t),
        (A(".21"), A("1.39") * t),
        (A(".11") + A("1.02") * t, A("1.80") * t),
        (A(".22") + A(".90") * t, A("1.66") * t),
    ]:
        if not one(v, dJ, dM) > goal:
            return 2
    if not rot(v):
        return 3
    return "ok"


def checkS(e, y, t, q):
    v = Angles(e, y, q, t)
    if v.z.F < 0 or v.z.s < 0 or v.delta < 0:
        return "out"
    if not v.delta > 0:
        return 4
    # Rotation at the stationary tilt.
    if v.z.F.contains(0):
        if not one(v, A("2.3") * e, A("2.1") * e) > goal:
            return 5
        if not rot(v):
            return 6
    T, z1, z2, b, L = shifts(v.z)
    z = z1.max(z2).max(A(0))
    # Original paired measure with repair.
    xi = v.Y - b
    weight = (
        v.M
        - v.J
        - 2 * (v.delta + v.gamma)
        + ((v.J - v.C) / 2).tan()
        + v.d
        + 2 * T
        + v.Y
        - xi
    )
    w = weight - (2 + L) * z + 4 * z / (1 + T * T)
    if not w > goal:
        return 7
    return "ok"


def run(check, w, e1=".1865", t1=".288", start=8):
    from collections import Counter

    shape = [
        hull(".0837", e1),
        hull(".2495", ".256"),
        hull(".082", t1),
        hull(0, ".22" if check == check2 else ".30"),
    ]
    stack = [(shape[: len(w)], 0)]
    cnt = Counter()
    D = 0
    while stack:
        X, n = stack.pop()
        e, y, t = X[:3]
        D = max(n, D)
        if n < start:
            ret = 0
        elif t < 2 * (e * ((1 - 2 * y) / (2 * (1 - 2 * e * e * y))).sqrt()).asin():
            ret = "out"
        else:
            try:
                ret = check(*X)
            except (ValueError, ZeroDivisionError):
                ret = "error"
        cnt[ret] += 1
        if ret in ["out", "ok"]:
            continue
        assert n < 40, (ret, cnt, X)
        i = max(range(len(w)), key=lambda j: float(X[j].rad()) * w[j])
        v = X[i]
        m = v.mid()
        for h in (v.lower(), v.upper()):
            stack.append((X[:i] + [h.union(m)] + X[i + 1 :], n + 1))
    print(
        check.__name__,
        "leaves",
        cnt["out"] + cnt["ok"],
        "outside",
        cnt["out"],
        "checked",
        cnt["ok"],
        "depth",
        D,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    run(check2, [3, 3, 1, 1])
    run(checkM, [2, 3, 1])
    run(checkS, [3, 3, 1, 1], ".1351", ".165")
