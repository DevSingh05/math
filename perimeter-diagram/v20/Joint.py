"""Exact comparisons for weighted loss at a shared corner.

Run with assertions enabled and Two.py in the same directory. Inputs
are scaled by S = 10**28. Lower and upper angle bounds are represented
by their sines. The third input is sin(theta), theta = v - (pi-u)/2.
"""

from Two import I, S, C, root, e, half, low, high, params, mid, Q, add, sub
from collections import Counter
from functools import lru_cache


@lru_cache(None)
def setup(t0, t1, r0, r1):
    # The two parameter corners use the same clipping as Two.py.
    b, i, _, E = params(t0)
    B, j, rho, _ = params(t1)
    r = I(max(r0, rho.lo))
    R = I(min(r1, E.hi))
    if R < r:
        return "outside"
    k, H = 2 * b * r, 2 * B * R
    a, A = 1 / (2 * R), 1 / (2 * r)
    z, Z = half(A), half(a)
    if Z < Q(k, i, A):
        return "after"
    u, U = e, A
    for m in range(6):
        u = low(a, high(e, Q(k, i, half(u))))
        U = low(A, high(e, Q(H, j, half(U))))
    # u,U enclose the largest half-gap of the feasible full optimum.
    if A < u:
        return "after"

    def K(x):
        return 1 - H * C(x) / C(H * x)

    def upper(x, y):
        return (K(x) + K(y) + 2 * K(mid(x, y))) / 4

    def lower(x, y):
        p = mid(x, y)
        return (K(mid(x, p)) + K(mid(p, y))) / 2

    def top(x, y):
        p = mid(x, y)
        return (upper(x, p) + upper(p, y)) / 2

    def bot(x, y):
        p = mid(x, y)
        return (lower(x, p) + lower(p, y)) / 2

    # All slope ratios can use the right endpoint H of k.
    G = top(U, A)
    h = bot(z, half(U)) / G
    cost = 2 * (1 - h) / (1 - h / 2)
    return k, H, b, j, a, A, z, u, U, top, bot, G, h, cost


def test(t0, t1, r0, r1, x0, x1, boundary):
    if boundary and r0 >= 523618 * S // 1000000 and x1 <= 9 * S // 10000:
        return "boundary"
    L = setup(t0, t1, r0, r1)
    if type(L) == str:
        return L
    k, H, b, j, a, A, z, u, U, top, bot, G, h, cost = L
    x, X = I(x0), I(x1)
    X = low(X, sub(A, z))
    if X < x:
        return "angle"
    # bound ratio J
    lo = low(half(U), sub(a, X))
    hi = low(half(u), sub(A, x))
    J = bot(sub(lo, X), lo) / top(hi, low(A, add(hi, X)))
    # lower angle at chord and sine derivative
    v = add(z, x)
    V = low(A, add(z, X))
    tmax = mid(sub(A, b), sub(V, k * V))
    F = C(tmax)
    D = F / (1 + tmax)

    def probe(y):
        t = k * y / C(k * y)
        assert D < t, ("probe", t0, t1, r0, r1, x0, x1, D.hi, t.lo)
        return F * (D + (t - D) / (1 + t * D))

    val = probe(v)
    # The single-chord slope must pay for the increase in v.
    branch = val + 2 * J - 2
    if branch.lo <= 0:
        return "split"
    if cost < val:
        return "single"
    # lower ratio eta/Z
    M = x * bot(z, v) * C(sub(A, u)) / (sub(A, u) * G * (1 - h / 2))
    if cost < val + branch * M:
        return "secant"
    w = sub(z, X)
    if not 1 - j < 2 * k * w * k * w:
        return "split"
    # Lower bound at the shared corner, including the offset.
    halfs = root((1 - tmax) / 2)
    quarter = root((1 - root((1 + j) / 2)) / 2)
    eps = high(I(0), sub(k * u, 3 * quarter - 4 * quarter * quarter * quarter))
    base = 2 * F * halfs / (C(halfs) + 1 - 2 * eps * eps)
    assert base < val
    Cval = probe(u)
    # Mix with the single probe until the other end is tight.
    P = 0
    if val < Cval:
        P = base * (Cval - val) / (Cval - base)
    B = (1 - J) * (2 - base)
    assert B.lo >= 0
    for y in [P, 0]:
        slope = branch - y * J
        if slope.lo <= 0:
            continue
        if cost < val + y + slope * M:
            return "weighted" if type(y) == I else "secant"
        if cost < 2 * base and (cost - val - y) * B < (2 * base - cost) * slope:
            return "mix" if type(y) == I else "pair"
    return "split"


def run(tlow, thigh, boundary=False, weights=(10, 40, 1)):
    stack = [
        (
            0,
            (
                (tlow * S // 1000000, thigh * S // 1000000),
                (S * 517 // 1000, S * 541 // 1000),
                (0, S // 2),
            ),
        )
    ]
    counts = Counter()
    depth = 0
    while stack:
        n, row = stack.pop()
        try:
            out = test(*(i for x in row for i in x), boundary)
        except AssertionError:
            # Too wide for the radical or angle comparisons.
            if n >= 65:
                raise
            out = "split"
        if out != "split":
            counts[out] += 1
            depth = max(n, depth)
            continue
        assert n < 65, (n, [(x / S, y / S) for x, y in row], counts, out)
        i = max(range(3), key=lambda i: (row[i][1] - row[i][0]) * weights[i])
        l, h = row[i]
        m = (l + h) // 2
        stack.extend(
            (n + 1, row[:i] + (part,) + row[i + 1 :]) for part in [(l, m), (m, h)]
        )
    print(
        tlow,
        thigh,
        weights,
        counts,
        "total",
        sum(counts.values()),
        "depth",
        depth,
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    assert params(452973 * S // 1000000)[2].lo > S * 517 // 1000
    assert params(424000 * S // 1000000)[3].hi < S * 541 // 1000
    run(424000, 452970)
    run(452970, 452973, boundary=True)
