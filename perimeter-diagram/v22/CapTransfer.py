"""Transport of a perimeter comparison from the tie to larger half-gaps.

Keep beside Gain.py, Cap.py, Meridian.py, Late.py, Beyond.py,
TiltTail.py and dependencies. Use python-flint 0.9.0 with assertions on.
"""

from collections import Counter
from Gain import A, full, ctx, pi
from Cap import geometry
from Meridian import fields
from Late import shrink, shape
from Beyond import shifts
from TiltTail import Angles, hull

ctx.prec = 112
ctx.cap = 2
upper = A("2.80")


def cap(e, y):
    k = 1 - 2 * e * e * y
    return 2 * (e * ((1 - 2 * y) / (2 * k)).sqrt()).asin()


def enough(e, y, tau, z, w, p=upper):
    # Verify the monotonicity and transport tests at the largest
    # adverse side offset. The variable y denotes the tie ordinate.
    rho = full(e, pi / 3)[0]
    t = cap(e, rho)
    if not 0 < t < tau < A(".20"):
        return False
    x = e * e
    k = 1 - 2 * x * y
    r = 1 - 2 * x * rho
    T = k / (2 * x)
    kappa = tau.cos() * (k + r) / (k * tau.sin() + r * t.sin())
    z = z.max(A(0))
    if not z < A(".10"):
        return False
    a = kappa * (z.sin() + ((tau - t) / 2).tan())
    if not kappa * y * z.cos() > T * z.sin() * (1 + a):
        return False
    # excess = K y - 1. The paired mass is bounded below by w.
    b = 2 * T * (z / 2).sin() ** 2
    excess = (a * y - b) / (y + b)
    return w - A("1.540") > excess * (p - w)


def offset(x, c, d, a, f):
    return 2 * (x * c.sin() / ((d - a) / 2).cos()).asin() - f


def two(e, y, q):
    tau = cap(e, y)
    # Through the merger, using the width loss of the repaired test.
    F, _, _, _, T, chi, _, _, _, aa, bb, f, h = fields(e, y, tau, q)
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
    a = offset(e * e, aa[2], aa[4], aa[0], f)
    b = offset(e * e, bb[2], bb[4], bb[0], h)
    if enough(e, y, tau, a.max(b), weight - loss):
        return "ok"
    return 1


def rotation(e, y, tau, z, v, p=upper):
    # An unshifted single-direction test suffices through tilt .5.
    a = v.delta + v.gamma
    if not (0 < v.L < pi / 2 and 0 < a < A(".5") and 0 < v.gamma < A(".1")):
        return 2
    if not (2 * v.L + a < pi):
        return 3
    if not (v.j > A(".01875") and v.M + 2 * v.j.atan() - v.f > A(".5")):
        return 4
    base = v.M - v.J + ((v.J - v.C) / 2).tan() + v.d + v.j
    w = base - v.gamma**3 / 3 - a * v.gamma**2 / 2
    if enough(e, y, tau, z, w, p):
        return "ok"
    return 5


def merger(e, y):
    tau = cap(e, y)
    # The full and merger values agree at this tie.
    q = shrink(e, y, tau)
    if q is None:
        return "out"
    v = shape(e, y, tau, q)
    fp = 2 * v.gamma - v.f
    a = offset(e * e, v.J + pi / 2, v.C + pi / 2, v.A + pi / 2, fp)
    b = 2 * (e * e).asin() - fp
    return rotation(e, y, tau, a.max(b), v, geometry(e, y, q, 3).min(upper))


def stationary(e, y, q):
    # From merger to stationary tilt and, at F=0, the rotation
    # and single-direction tests for the remaining tilts.
    v = Angles(e, y, q)
    z = v.z
    if z.F < 0 or z.s < 0 or v.delta < 0:
        return "out"
    if not v.delta > 0:
        return 6
    b = offset(z.x, z.c, z.d, z.b, z.f)
    a = offset(z.x, z.l, z.h, z.a, 2 * z.i - b)
    if z.F.contains(0):
        check = rotation(e, y, z.tau, a.max(b), v)
        if check != "ok":
            return check
    T, z1, z2, j, L = shifts(z)
    defect = z1.max(z2).max(A(0))
    base = v.M - v.J + ((v.J - v.C) / 2).tan() + v.d + j
    weight = base - 2 * (v.delta + v.gamma) + 2 * T
    w = weight + defect * (4 / (1 + T * T) - 2 - L)
    if enough(e, y, z.tau, a.max(b), w):
        return "ok"
    return 7


def run(check, domain, weights):
    cnt = Counter()
    stack = [(domain, 0)]
    level = 0
    while stack:
        box, n = stack.pop()
        level = max(n, level)
        try:
            ret = check(*box) if n >= 7 else 0
        except (ValueError, ZeroDivisionError):
            ret = "error"
        cnt[ret] += 1
        if ret in ("out", "ok"):
            continue
        assert n < 40, (box, ret, cnt)
        i = max(range(len(box)), key=lambda j: float(box[j].rad()) * weights[j])
        a = box[i]
        m = a.mid()
        for b in (a.upper(), a.lower()):
            stack.append((box[:i] + [m.union(b)] + box[i + 1 :], n + 1))
    print(
        check.__name__,
        "leaves",
        cnt["out"] + cnt["ok"],
        "outside",
        cnt["out"],
        "checked",
        cnt["ok"],
        "depth",
        level,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    assert pi - 2 * A(".512").acos() + 2 * (1 - A(".512") ** 2).sqrt() < upper
    y = hull(".2495", ".256")
    assert cap(hull(".0837", ".1865"), y) < A(".20")
    run(two, [hull(".0837", ".1865"), y, hull("0", ".22")], (4, 2, 1))
    run(merger, [hull(".135", ".1865"), y], (3, 2))
    run(stationary, [hull(".0837", ".1351"), y, hull("0", ".30")], (3, 3, 1))
