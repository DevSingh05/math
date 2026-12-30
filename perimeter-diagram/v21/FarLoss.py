"""A quantitative loss for large tilts by interpolation in five directions.

Run with python-flint 0.9.0 and assertions enabled. Keep with Gain.py
and Curve.py.
"""

from collections import Counter
from flint import arb as A, arb_series as J, ctx
from Gain import full

ctx.prec = 144
ctx.cap = 2
pi = A.pi()
D = A("1.16")
L = A("1.22")


def gap(e, p, vertex, b, ymin):
    y, P = full(e, p)
    k = 1 - 2 * e * e * y
    a = 2 * (e * ((1 - 2 * y) / (2 * k)).sqrt()).asin()
    u, v = [(a, a), (b, b), (a, (3 * b - a) / 2)][vertex]
    c = y * D.cos() + D.sin() * (1 + (y * L.cos() + y - 1) / L.sin() - e * e / 6)
    h = y - ymin
    return (
        P
        - h
        - A("2.5") * h**2
        - (pi - D - L)
        - (y + c) * (D / 2).tan()
        - (L / 2).tan()
        - (1 + y - c) * (D / 2 - u).tan()
        - 2 * y * ((u + v).tan() + (L / 2 - v).tan())
    )


def check(e, p, b, ymin):
    y, _ = full(e, p)
    if y < ymin:
        return "outside"
    if not 0 < y < A(".34"):
        return None
    for i in range(3):
        low = gap(e.mid(), p.mid(), i, b, ymin)
        low += gap(J([e, 1]), p, i, b, ymin)[1] * (e - e.mid())
        low += gap(e, J([p, 1]), i, b, ymin)[1] * (p - p.mid())
        if not low > A(".0001"):
            return None
    return "strict"


def run(q, ymin):
    b = (pi / 2 - A(q)) / 3
    assert 0 < 3 * b < D < L < pi / 2
    assert D.cos() * L.cos() > (D + L).sin() / 6
    y = A(".34")
    assert y * D.cos() + D.sin() * (1 + (y * L.cos() + y - 1) / L.sin()) < 1
    stack = [(0, A(".0837").union(A(".187")), (pi / 3).union(A("1.47")))]
    counts = Counter()
    depth = 0
    while stack:
        d, e, p = stack.pop()
        if d >= 8:
            try:
                verdict = check(e, p, b, A(ymin))
            except (ValueError, ZeroDivisionError):
                verdict = None
            if verdict:
                counts[verdict] += 1
                depth = max(depth, d)
                continue
        assert d < 38, (d, e, p)
        first = e.rad() * 3 > p.rad()
        x = e if first else p
        a = x.mid()
        for z in [x.lower().union(a), a.union(x.upper())]:
            stack.append((d + 1, z, p) if first else (d + 1, e, z))
    print(q, ymin, "leaves", sum(counts.values()), counts, "depth", depth)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    run(".5", ".2495")
    run(".6", ".245")
