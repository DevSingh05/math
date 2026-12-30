"""Smaller half-gaps on the full side of the first transition.

Ratios of secant means are bounded at the limiting kernel sec².

Use python-flint 0.9.0 with assertions enabled.
Angular inputs here are angles in radians.
"""

from flint import arb as A, ctx
from collections import Counter

ctx.prec = 144
pi = A.pi()

zero = A(0)


k = A(".9958")


def test(p, P, r, U, y, Y):
    # p,P bound the full angle, r,U the competitor angle,
    # and y,Y the displacement theta=q/2.
    if P < p or U < p:
        return "out"
    r = r.max(p)
    if U < r:
        return "out"
    Y = Y.min((3 * U - pi) / 2)
    if Y < y:
        return "out"
    z = (pi - U) / 2
    Z = (pi - r) / 2
    pz = (pi - P) / 2
    v = z + y
    V = U.min(Z + Y)
    w = z - Y

    def F(s):
        return s - (k * s.sin()).asin()

    def G(s):
        return (k * s.sin()).asin()

    d = pi / 2 - (F(U) + F(V)) / 2
    D = pi / 2
    if not A("1.50") < d or not D < 2 * G(v):
        return "split"
    C = d.sin()

    def single(x):
        return (d / 2).tan() + (G(x) - d / 2).tan()

    val = C * single(v)

    # Bound very short means by their endpoint values.
    def top(x, y):
        if y - x > A(".0001"):
            return (y.tan() - x.tan()) / (y - x)
        return 1 + y.max(x).tan() ** 2

    def bot(x, y):
        if y - x > A(".0001"):
            return top(x, y)
        return 1 + x.min(y).tan() ** 2

    # At fixed theta shift the center to min(Z,U-theta).
    zh = Z.min(U - y)
    zl = Z.min(U - Y)
    if not 0 < zl - Y or not 0 < z - Y:
        return "split"
    J = bot(zl - Y, zl) / top(zh, (zh + Y).min(U))
    slope = val + 2 * J - 2
    if not slope > 0:
        return "split"
    # The slope handles u=p and the fixed-X path from u<p.
    if U <= p:
        return "base"
    if not U > p:
        return "split"
    assert G(r) < d and G(v) < d
    den = top(P.min(U), U)
    H = bot(z, pz) / den
    if not 0 < H < 2:
        return "split"
    cost = 2 * (1 - H) / (1 - H / 2)
    if cost < val:
        return "single"
    div = U - p
    ratio = y / div
    M = ratio * bot(z, v) / (den * (1 - H / 2))
    if cost < val + slope * M:
        return "secant"

    # Move the shorter chord probe toward its unshared arc endpoint.
    shift = (D - 2 * G(w)).max(zero)
    if not D + shift < 2 * G(r) or not shift < d:
        return "split"
    eps = (G(r) - (3 * D + 2 * shift) / 4).max(zero)
    base = 2 * (d / 2).sin() / ((d / 2).cos() + (2 * eps).cos())
    if not (d / 2).tan() > base:
        return "split"
    cap = base.min(((d - shift) / 2).tan())
    if not base * C < val:
        return "split"
    # B K(s) >= B (1-k) = y_ordinate > .254.
    floor = A(".254")
    rate = shift.cos()
    adj = zero
    if not shift.is_zero():
        if not y > 0:
            return "split"
        adj = (1 - rate) / (floor * y)
    Cval = single(r)
    q = base * C
    vv = val / C
    fee = cap * (Cval - vv) / (Cval - base) if Cval > vv else zero
    # Charge the constant rotation cost against eta.
    sa = slope - fee * (C * rate * J + adj)
    if sa > 0 and cost < val + fee * C * rate + sa * M:
        return "weighted" if shift.is_zero() else "swivel"
    if shift.is_zero() and cost < 2 * q:
        if sa > 0 and (cost - val - fee * C) * (1 - J) * (2 - q) < (2 * q - cost) * sa:
            return "mix"
        if (cost - val) * (1 - J) * (2 - q) < (2 * q - cost) * slope:
            return "pair"
    return "split"


def run():

    weights = (1, 1, 2)
    windows = [
        (pi / 3, A("1.18")),
        (pi / 3, A("1.31")),
        (zero, A(".5")),
    ]
    stack = [(0, windows)]
    cnt = Counter()
    depth = 0
    while stack:
        d, row = stack.pop()
        verdict = test(*(x for pair in row for x in pair))
        if verdict != "split":
            cnt[verdict] += 1
            depth = max(depth, d)
            continue
        assert d < 60, (d, row, cnt)
        i = max(range(3), key=lambda j: float(row[j][1] - row[j][0]) * weights[j])
        a, b = row[i]
        mid = (a + b) / 2
        stack.extend(
            (d + 1, row[:i] + [pair] + row[i + 1 :]) for pair in [(a, mid), (mid, b)]
        )
    print("Leaves", sum(cnt.values()), cnt, "depth", depth)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    run()
