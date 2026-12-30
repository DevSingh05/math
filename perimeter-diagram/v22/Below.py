"""Comparison through the best full angle.

Run beside Gain.py and Curve.py using python-flint 0.9.0.
"""

from collections import Counter
from flint import arb as A, ctx
from Gain import full, start

ctx.prec = 144
pi = A.pi()


def angle(k, v):
    return v - (k * v.sin()).asin()


def K(k, v):
    return 1 - k * v.cos() / (1 - (k * v.sin()) ** 2).sqrt()


def val(e, p):
    y, _ = full(e, p)
    return 1 - 2 * e * e * y


def test(row):
    (e, E), (p, P), (v, V) = row
    P = P.min(start(e))
    z = (pi - P) / 2
    V = V.min(P)
    v = v.max(z)
    if p > P or v > V:
        return "outside"
    k = val(E, p)
    h = val(e, P)
    if not 0 < k < h < 1:
        return "split"
    g = (k * v.sin()).asin()
    d = pi / 2 - (angle(k, P) + angle(k, V)) / 2
    if not 2 * g > pi / 2 or not d > (h * V.sin()).asin():
        return "split"
    c = d.sin() * ((d / 2).tan() + (g - d / 2).tan())

    def mean(u, v, low):
        if v - u > A(".00001"):
            return (angle(h, v) - angle(h, u)) / (v - u)
        return K(h, u.min(v) if low else u.max(v))

    Z = (pi - p) / 2
    if not (2 * z - V > 0 and V < pi / 2):
        return "split"
    j = mean(2 * z - V, z, True) / mean(Z, V.max(Z), False)
    if c + 2 * j > 2:
        return "strict"
    return "split"


def run():
    low = A(".0837")
    high = A(".19")
    assert start(low) < A("1.47")
    assert (pi - A("1.47")) / 2 > A(".8")
    assert A("1.47") < pi / 2
    stack = [(0, ((low, high), (pi / 3, A("1.47")), (A(".8"), A("1.47"))))]
    count = Counter()
    depth = 0
    while stack:
        n, row = stack.pop()
        result = test(row)
        if result != "split":
            depth = max(n, depth)
            count[result] += 1
            continue
        assert n < 40, (n, row)
        i = max(range(3), key=lambda j: float(row[j][1] - row[j][0]) * [3, 1, 1][j])
        a, b = row[i]
        m = (a + b) / 2
        for pair in [(a, m), (m, b)]:
            stack.append((n + 1, row[:i] + (pair,) + row[i + 1 :]))
    print("Leaves", sum(count.values()), count, "depth", depth)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    run()
