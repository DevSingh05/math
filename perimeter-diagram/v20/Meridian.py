"""Comparison up to the moving merger tilt.

Run with python-flint 0.9.0 and remain beside Gain.py and Curve.py.
"""

from collections import Counter
from Gain import full
from flint import arb as A, arb_series as J, ctx

ctx.prec = 112
ctx.cap = 2
pi = A.pi()


def fields(e, y, tau, q):
    x = e * e
    B = 1 / (2 * x)
    k = 1 - 2 * x * y
    i = x.asin()
    u = pi / 2 - tau
    U = k * tau.cos()
    v = (pi / 2 + tau + q) / 2
    w = (pi / 2 + tau - q) / 2

    def g(v):
        V = (1 - (k * v.sin()) ** 2).sqrt()
        t = 2 * y * (1 - x * y) / (V + k * v.cos())
        return (
            (2 * x * t * v.sin()).asin(),
            t / V,
            2 * y * (1 - x * y) * k * v.sin() / V**3,
        )

    f, K, r = g(v)
    h, N, z = g(w)
    avg = (f + h) / 2
    chi = (B * avg.sin()).asin()
    C = avg.cos() / chi.cos()
    xi = -q + (f - h) / 2
    F = q + tau + i - chi - (3 * f - h) / 2
    Fq = 1 - C * (K - N) / 4 - x * (3 * K + N) / 2
    Fu = -1 + C * (K + N) / 4 + x * (3 * K - N) / 2
    alpha = -Fu / Fq
    T = ((chi - avg) / 2).tan()
    H = chi.tan() - T

    def side(a, sg):
        b = a - tau
        b1 = pi / 2 + sg * q - a
        X = -b.sin()
        Y = 2 * U - b.cos()
        D = 2 * U * (y * tau.cos() + (a / 2).sin() / x * (tau - a / 2).sin()) + x
        j = D.acos()
        p = (j / 2).tan()
        d = (X / Y).atan() + (j.sin() / (B - D)).atan()
        c = j + d
        zl = pi / 2 - chi - sg * xi
        delta = 2 * (x * c.sin() / ((d - b) / 2).cos()).asin() - a
        ZZ = d + tau - a / 2
        Z1 = (
            2 * (delta / 2).sin() ** 2
            - 2 * (a / 2).sin() * ZZ.sin()
            + 4 * x * y * tau.sin() * d.sin()
        )
        Z2 = (
            delta.sin() - 2 * (a / 2).sin() * ZZ.cos() + 4 * x * y * tau.sin() * d.cos()
        )
        R = (Z1 + p * Z2) * B
        U1 = (d - b).sin() / j.sin()
        V = (c - b).sin() / j.sin()
        L = 2 * ((d - b) / 2).sin() ** 2 + p * (d - b).sin()
        dL = (
            -(1 + V) * ((d - b).sin() + p * (d - b).cos())
            + (1 + p * p) / 2 * (V - B * U1) * (d - b).sin()
        )
        defect = H - L / (zl - b).sin()
        return b, b1, c, zl, d, j, defect, L, dL, R

    aa = side(f, 1)
    bb = side(h, -1)
    L, R, T1 = aa[7:]
    M, S, T2 = bb[7:]
    curvature = (
        (1 - C) * (r + z)
        + L * r
        + M * z
        + 2 * x * (R * K * K + S * N * N)
        - (1 - 4 * x * x) * chi.sin() / (2 * chi.cos() ** 3) * (K - N) * (K - N)
    ) / 4
    pi1 = T1 + (L + 2 * x) * K * (alpha - 1) / 2 - N * (alpha + 1) + 1
    pu = T1 + T2 - (L * K + M * N) / 2 - (1 - C) * (K + N) / 2
    return F, Fq, Fu, alpha, T, chi, curvature, pi1, pu, aa, bb, f, h


def hull(a, b):
    return A(a).union(A(b))


def check(E):
    e, y, tau, q = E
    x = e * e
    k = 1 - 2 * x * y
    u = pi / 2 - tau
    m = 2 * (e * ((1 - 2 * y) / (2 * k)).sqrt()).asin()
    if tau < m:
        return "outside"
    F, Fq, Fu, alpha, T, chi, curv, p1, pu, aa, bb, f, h = fields(e, y, tau, q)
    if not Fq > 0:
        return 1
    if F > 0:
        return "above"
    if not 0 < chi < A(".5") or not 0 < alpha < 1:
        return 2
    if not 0 < f or not 0 < h:
        return 3
    z = (pi / 2 + tau) / 2
    v = z + q / 2
    w = z - q / 2
    if not (0 < w and v < u):
        return 4

    def K(v):
        V = (1 - (k * v.sin()) ** 2).sqrt()
        return 2 * y * (1 - x * y) / (V * (V + k * v.cos()))

    if not (
        1
        - x * (K(v) + K(w)) / 2
        - (K(v) - K(w)) * ((f + h) / 2).cos() / (4 * chi.cos())
        > 0
    ):
        return 4
    for w, sign in [(aa, 1), (bb, -1)]:
        b, b1, c, z, d, j = w[:6]
        if not (
            -A(".5") < b < 0
            and 0 < d < c < pi / 2
            and 0 < j < pi / 2
            and 0 < c < b1
            and d < z < b1
            and -b < d
            and j + 2 * chi < pi
            and z - c < pi - 2 * chi
            and b1 - b < pi
        ):
            return 5
        if not 2 * k * u.sin() - b.cos() > 0:
            return 6
    if not (aa[4] + bb[0] > 0 and bb[4] + aa[0] > 0):
        return 7
    if not y + f / (2 * x) < 1 - y:
        return 8
    if not curv > 0:
        return 9
    if F.contains(0):
        mval = fields(e, y, J([tau, -1]), J([q, alpha]))
        if not mval[7][1] > 0:
            return 10
    if not (aa[6] < 0 and bb[6] < 0):
        if not (pu > 0 and 0 < T < A(".25")):
            return 11
        val = fields(e, y, J([tau, -1]), q)
        if not (val[9][6][1] > A(".5") or aa[6] < 0):
            return 12
        if not (val[10][6][1] > A(".5") or bb[6] < 0):
            return 13
        if not -A(".22") < val[4][1] < 0:
            return 14
    return "checked"


def run():
    for i in range(1024):
        e = A(".0837") + A(".0514") * (i + A(".5 +/- .5")) / 1024
        assert full(e, A("1.18"))[0] > A(".256")
    assert pi / 2 - A("1.18") < A(".391")
    assert 2 * (A(".0837") * ((1 - 2 * A(".256")) / 2).sqrt()).asin() > A(".082")
    box = [
        hull(".0837", ".1351"),
        hull(".1", ".256"),
        hull(".082", ".391"),
        hull(0, ".22"),
    ]
    stack = [(box, 0)]
    counts = Counter()
    depth = 0
    while stack:
        a, d = stack.pop()
        depth = max(d, depth)
        try:
            r = check(a) if d >= 8 else 0
        except (ValueError, ZeroDivisionError):
            r = 99
        if isinstance(r, str):
            counts[r] += 1
            continue
        assert d < 36, (r, d, a)
        j = max(range(4), key=lambda i: float(a[i].rad()) * [4, 2, 1, 0.8][i])
        v = a[j]
        m = v.mid()
        stack.extend(
            (a[:j] + [m.union(w)] + a[j + 1 :], d + 1) for w in [v.upper(), v.lower()]
        )
    print("Leaves", sum(counts.values()), counts, "depth", depth)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    run()
