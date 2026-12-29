"""Geometry, monotonicity in tilt and the low-tilt upper bound.
Use beside Cap.py with python-flint 0.9.0 and assertions enabled.
"""

from Cap import A, pi, data, geometry


def side(e, tau, y, x, k, t):
    h = t.sin()
    d = (1 - (k * h) ** 2).sqrt()
    a = 2 * y * (1 - x * y) / (d + k * t.cos())
    f = (2 * x * a * h).asin()
    r = a / d
    u = r * (2 - 2 * x * r) * k * h / d
    alpha = f - tau
    cd = 2 * (-(alpha / 2).sin() * (1 - x).sqrt() / e).asin()
    D = (-alpha.sin() / (1 - 2 * x + 2 * (alpha / 2).sin() ** 2)).atan() + (
        2 * x * cd.sin() / (1 - 2 * x * cd.cos())
    ).atan()
    l = D - alpha
    p = (cd / 2).tan()
    p1 = -(1 + p * p) * (1 - x).sqrt() * (alpha / 2).cos() / (2 * e * (cd / 2).cos())
    K = 2 * (l / 2).sin() ** 2 + p * l.sin()
    t1 = -(cd + l).sin() / cd.sin() - 1
    K1 = t1 * (l.sin() + p * l.cos()) + p1 * l.sin()
    return f, alpha, D, cd + D, r, u, K, K1


def test(e, y, q, mode):
    x = e * e
    k = 1 - 2 * x * y
    tau = (e * ((1 - 2 * y) * (1 - x + k)).sqrt() / k).asin()
    z = (pi / 2 + tau) / 2
    a, f, d, c, r, u, K, K1 = side(e, tau, y, x, k, z + q / 2)
    b, g, D, C, s, v, M, M1 = side(e, tau, y, x, k, z - q / 2)
    h = (a + b) / 2
    j = h.sin() / (2 * x)
    if not 0 < j < A(".49"):
        return False
    X = j.asin()
    L = X - h
    T = (1 - 4 * x * x) * j * j / (X.cos() * (X.cos() + h.cos()))
    N = 1 - x * (r + s) / 2 - (r - s) * h.cos() / (4 * X.cos())
    hess = (
        (K - T) * u
        + (M - T) * v
        + 2 * x * (K1 * r * r + M1 * s * s)
        - (1 - 4 * x * x) * j * (r - s) ** 2 / (2 * X.cos() ** 3)
    )
    if not (hess > 0 and N > 0 and d + g > 0 and D + f > 0):
        return False
    if mode is not None:
        H = ((X + h) / 2).sin() / (X.cos() * (L / 2).cos())

    def test_one(a, f, d, c, B):
        Z = B - L
        if not (
            0 < a < A(".13")
            and -A(".35") < f < 0
            and 0 < d < c < pi / 2
            and 0 < B - f < pi
            and 0 < L
            and Z - c < A(".75")
            and y * y + k * (a / (2 * x)) ** 2 < (1 - y) ** 2
        ):
            return False
        if mode is None:
            return True
        V = ((d - f) / 2).sin() / (((c - f) / 2).cos() * ((c - d) / 2).cos())
        W = (B - f).sin()
        p = ((B - c).sin() * V - T) * (c - f).sin() / W
        q = ((c - f).sin() * V - (Z - f).sin() * H) * L.sin() / W
        if mode == 0:
            return p > 0 and q > 0
        delta = y - A(".256")
        error = (mode * delta + 6 * delta**2) / A("3.5")
        return (
            p + error > 0
            and q + error > 0
            and p > (c - f).cos() - 1
            and q > L.cos() - 1
        )

    return test_one(a, f, d, c, pi / 2 + q - a) and test_one(b, g, D, C, pi / 2 - q - b)


def cover(e, y, q, mode, d=0):
    if d >= 8:
        if geometry(e, y, q.lower(), 0)[0] > 0:
            return 1, d
        if test(e, y, q, mode):
            return 1, d
    if d >= 36:
        raise ArithmeticError(e, y, q, mode)
    z = [e, y, q]
    k = max(range(3), key=lambda i: float(z[i].rad()) * [5, 3, 1][i])
    v = z[k]
    m = v.mid()
    z[k] = v.lower().union(m)
    a = cover(*z, mode, d + 1)
    z[k] = m.union(v.upper())
    b = cover(*z, mode, d + 1)
    return a[0] + b[0], max(a[1], b[1])


def verify():
    for row, m in zip(data, [None, "1.7", "1.1", ".7", ".30"], strict=True):
        e0, e1, p1, y0, y1, L = row
        e = A(e0).union(A(e1))
        q = A(0).union(A(".28"))
        edge = A(".20") if m is None else A(".256")
        print(e0, e1, "exact", cover(e, A(y0).union(edge), q, 0))
        mode = None if m is None else A(m)
        print(e0, e1, "remaining", cover(e, edge.union(A(y1)), q, mode))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verify()
