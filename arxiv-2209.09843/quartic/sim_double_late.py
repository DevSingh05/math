"""Exact simultaneous arrivals, doubled coordinate, first change beyond 2f.

Use Python 3 with assertions. See DoubleLate.md for notation and exhaustiveness.
"""

from collections import Counter
from itertools import product
from fractions import Fraction as F


def par():
    """Equations for X and C at n+2f, including the case e=0."""
    for e, T, r, s, z, x, y, w in product(range(2), (1, 2), *([range(2)] * 6)):
        if y + w > 1 or s + z > 1:
            continue
        h = 2 - e
        tau = 1 + r - s - e * z
        E = s + 2 * z
        # 2X - h C = y+2w-2-(1+e)E+e
        # eX - 2h C = -x+y+ew-(1+e)*(1-tau)-h*(2*T-tau)
        a = y + 2 * w - 2 - (1 + e) * E + e
        b = -x + y + e * w - (1 + e) * (1 - tau) - h * (2 * T - tau)
        X = F(2 * a - b, 4 - e)
        if X.denominator != 1:
            continue
        X = int(X)
        C = F(2 * X - a, h)
        d = 2 * (T - C) - tau
        if not d or d.denominator != 1:
            continue
        yield e, T, r, s, z, x, y, w, X, C, int(d)


def params(q, Q, P3, Q3, R4, S4, W4, i, j, lam):
    """Two residual coordinates at 4f and the reconstructed field data."""
    e, T, r, s, z, x, y, w, X, C, d = q
    tau = 1 + r - s - e * z
    E = s + 2 * z
    J0 = max(-X, 0)
    bw = -2 - X
    aw = 1 - J0
    S = T - C
    U = Q - lam
    L = T - 1 + lam
    B0 = i - j + 1 - s + bw * z
    D0 = j + s - 1 + aw * z
    mu = C + E - 1
    B = S * C - L - d * mu / 2
    A = (
        3 * F(d, 2) * B0
        - (F(3 * tau, 2) + T) * B
        + T * (1 - C)
        - 3 * T * lam
        + 2 * C * lam
        - d * U
    )
    M = A + F(d, 2) * B0 - F(tau, 2) * B
    N = (-d * D0 + tau * A) / 2
    a2u = (mu * T + B + B0) / 2
    a3u = S * a2u + (mu * (T * C - L) + (B + B0) * C + A + D0) / 2
    gam = (a3u - C * a2u - B * mu / 2) / d
    cu2 = U - (B + B0) / 2 - a2u
    l4 = (
        S4
        + 2 * (W4 + j - Q3)
        - i
        - j
        + s * (C - 1 - mu / 2)
        + z * (bw + 2 * C - e * mu / 2)
        - r * mu / 2
        - mu / 2
        + a2u
        - gam
    )
    c4 = (
        R4
        + e * (i - P3)
        - S4
        - e * (W4 + j - Q3)
        + s * (d - S)
        + z * (2 * d - e * S)
        + r * (1 - S)
        + 1
        - S
        + mu * d / 2
        + S * S
        - cu2
    )
    return c4, l4, L, M, N, A, B, U, B0, D0


def ops(T, L, M, N):
    """Multiplication modulo the monic quartic."""

    def mul(a, b):
        out = [0] * 7
        for i, v in enumerate(a):
            for j, w in enumerate(b):
                out[i + j] += v * w
        for i in range(6, 3, -1):
            for j, v in enumerate((-N, M, -L, T)):
                out[i + j - 4] += out[i] * v
        return tuple(out[:4])

    return mul


def add(*terms):
    return tuple(sum(k * v[i] for k, v in terms) for i in range(4))


def complete(T, L, M, N, u, c, w, counts):
    mul = ops(T, L, M, N)
    a = (0, 1, 0, 0)
    b = (1, -1, 0, 0)
    # Subtract the fixed counts in the power basis, then fill in i,j.
    single = (u, c, w)
    vect = add(
        *zip(counts, single + tuple(mul(p, q) for p in (a, u) for q in (b, c, w)))
    )
    if vect[2] or vect[3]:
        raise ValueError((counts, vect))
    j = 1 - vect[0]
    i = j - vect[1]
    return i >= 0 and j >= 0 and i * j == 0 and i == int(i) and j == int(j)


def filt():
    """Solve for i-j and lambda and require all lower coordinates to fit."""
    t = Counter()
    for q in par():
        e, T, r, s, z, x, y, w, X, C, d = q
        for Q, P3, Q3, R4, S4, W4 in product((1, 2), *([range(2)] * 5)):
            if P3 + r > 1 or Q3 + s + z > 1 or W4 + S4 > 1:
                continue

            def fn(i, j, lam):
                return params(q, Q, P3, Q3, R4, S4, W4, i, j, lam)

            val = fn(0, 0, 0)
            X3 = -val[0] / (1 + e)
            if X3.denominator != 1:
                continue
            i = max(0, int(X3))
            j = max(0, -int(X3))
            if i < P3 or j < Q3:
                continue
            lam = 4 * fn(i, j, 0)[1]
            c4, l4, L, M, N, A, B, U, B0, D0 = fn(i, j, lam)
            assert not c4 and not l4
            t["eq"] += 1
            if any(x1 != int(x1) for x1 in (L, M, N)) or not N or not 1 - T + L - M + N:
                continue
            t["int"] += 1
            u = tuple(k / d for k in (-A, -B, -C, F(1)))
            c = add((1, (1, -1, 1, 0)), (-1, u))
            ww = add((1, (1 - max(-X, 0), -2 - X, 2, 0)), (-e, u))
            if not complete(
                T,
                L,
                M,
                N,
                u,
                c,
                ww,
                (x + e * max(X, 0), y, w + max(-X, 0), abs(X), 1, 1, 1 + e, 0, 0),
            ):
                continue
            t["n+2f"] += 1
            if not complete(
                T,
                L,
                M,
                N,
                u,
                c,
                ww,
                (R4 + e * (i - P3), S4, W4 + j - Q3, i + j, s, z, r, 1, 0),
            ):
                continue
            t["4f"] += 1
            yield (
                q,
                Q,
                P3,
                Q3,
                R4,
                S4,
                W4,
                i,
                j,
                (T, int(L), int(M), int(N)),
                u,
                c,
                ww,
            )
    print("After each stage", dict(t))
    assert list(t.values()) == [160, 47, 1, 1]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert len(list(par())) == 29
    final = list(filt())
    assert len(final) == 1
    item = final[0]
    assert item[-4] == (1, 0, -2, -1)
    assert item[-3] == (-1, 0, 1, -1)
    print("Only residual u has coefficients", item[-3])
