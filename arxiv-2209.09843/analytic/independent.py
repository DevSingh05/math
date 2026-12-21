"""Second verification of last.json. Only integer operations, no solver.
Use fraction-free Gauss-Jordan elimination and a separate row generator.
"""

import json
from itertools import combinations, combinations_with_replacement
from pathlib import Path


def inner(u, v):
    return sum(a * b for a, b in zip(u, v))


def gram_inverse(A):
    """Positive definite test and exact inverse via fraction-free pivots."""
    n = len(A)
    R = [list(row) + [int(i == j) for j in range(n)] for i, row in enumerate(A)]
    d = 1
    for j in range(n):
        a = R[j][j]
        if a <= 0:
            return None
        for i in range(n):
            if i == j:
                continue
            b = R[i][j]
            t = []
            for x, y in zip(R[i], R[j]):
                val, r = divmod(a * x - b * y, d)
                assert not r
                t.append(val)
            R[i] = t
        d = a
    I = [u[n:] for u in R]
    assert all(
        inner(x, y) == d * (i == j) for i, x in enumerate(I) for j, y in enumerate(A)
    )
    return I, d


def sub(A, S):
    return [[A[i][j] for j in S] for i in S]


def faces(J):
    for s in range(1, len(J) + 1):
        yield from combinations(J, s)


def bounds(Q):
    # Any 1-weight partner paired with a unit or a lighter label excludes
    # a second such pair and additional first-die units.
    free = (1, 2, 3, 4, 6, 7, 8, 9)
    pd = []
    for S in faces(free):
        A = sub(Q, S)
        p = range(1, len(S))
        # minimize on the face of the standard simplex anchored at S[0]
        T = [[A[i][j] - A[0][j] - A[i][0] + A[0][0] for j in p] for i in p]
        result = gram_inverse(T)
        if result:
            M, d = result
            rhs = [A[0][0] - A[0][i] for i in p]
            u = [inner(row, rhs) for row in M]
            if min([d - sum(u)] + u) > 0:
                assert d * A[0][0] - inner(u, rhs) > 0
        result = gram_inverse(A)
        if result:
            M, d = result
            pd.append((S, M, d))
    return free, pd


def score_check(c):
    l = c[:10]
    Q = [[0] * 10 for _ in range(10)]
    for v, (i, j) in zip(c[10:], combinations_with_replacement(range(10), 2)):
        Q[i][j] += v
        Q[j][i] += v
    free, pd = bounds(Q)
    zero = (0,) * 10
    queue = [(zero, frozenset(free))]
    for j in [0, 5]:
        queue.append((tuple(int(k == j) for k in range(10)), frozenset(range(6, 10))))
    seen = 0
    while queue:
        x, S = queue.pop()
        seen += 1
        assert seen < 100000
        qx = [inner(r, x) for r in Q]
        base = inner(x, qx) + 2 * inner(l, x)
        assert base >= 0
        # A first negative stationary point suffices to trigger branching.
        for I, M, d in pd:
            if not all(j in S for j in I):
                continue
            g = [l[i] + qx[i] for i in I]
            y = [-inner(row, g) for row in M]
            if min(y) > 0 and d * base + inner(g, y) < 0:
                j = I[y.index(max(y))]
                queue.append((x, S - {j}))
                queue.append((tuple(t + (k == j) for k, t in enumerate(x)), S))
                break
    return seen


def sum_rows():
    V = [(1, 0, 0), (1, -1, 0), (-1, 1, 1), (1, 0, -2), (0, -1, 2)]
    V = V + [(z, x - z, y) for x, y, z in V]

    # Pick any linearly independent triple of smallest weights as needed.
    def det(a, b, c):
        return (
            a[0] * (b[1] * c[2] - b[2] * c[1])
            - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0])
        )

    b = 10**8
    a = 68232780
    assert a**3 + a * b * b < b**3 < (a + 1) ** 3 + (a + 1) * b * b
    weights = [
        x * b * b + y * (a + (y < 0)) * b + z * (a + (z < 0)) ** 2 for x, y, z in V
    ]
    assert min(weights) > 0
    I = next(
        t
        for t in combinations(sorted(range(10), key=weights.__getitem__), 3)
        if det(*(V[i] for i in t))
    )
    X, Y, Z = (V[i] for i in I)
    d = det(X, Y, Z)
    J = sorted(set(range(10)) - set(I), key=lambda i: -weights[i])
    row = [0] * 10

    def extend(i, remain, vector):
        if i == len(J):
            val = [det(vector, Y, Z), det(X, vector, Z), det(X, Y, vector)]
            if all(q % d == 0 and q * d >= 0 for q in val):
                for k, q in zip(I, val):
                    row[k] = q // d
                assert tuple(inner(row, col) for col in zip(*V)) == (1, 0, 0)
                yield tuple(row)
            return
        k = J[i]
        for m in range(1 + remain // weights[k]):
            row[k] = m
            yield from extend(
                i + 1,
                remain - m * weights[k],
                tuple(t - m * s for t, s in zip(vector, V[k])),
            )

    return set(extend(0, b * b, (1, 0, 0)))


def evaluate(r, u, endpoint):
    c, v = u
    cost = inner(r, c[:10])
    for k, (i, j) in zip(c[10:], combinations_with_replacement(range(10), 2)):
        cost += k * r[5 * (i // 5) + j % 5] * r[5 * (j // 5) + i % 5]
    return 10 * cost + (10 - endpoint) * inner(v, r[5:]) - endpoint * inner(v, r[:5])


def main():
    table = sum_rows()
    first = (0, 1, 0, 0, 0, 1, 0, 0, 0, 0)
    assert len(table) == 123 and first in table
    cert = json.loads(Path(__file__).with_name("last.json").read_text())
    assert [(a, b) for a, b, _ in cert] == [(0, 3), (3, 6), (6, 9), (9, 10)]
    for a, b, (u, v) in cert:
        for c, L in (u, v):
            assert len(c) == 65 and len(L) == 5 and all(type(q) is int for q in c + L)
        for r in table:
            vals = [
                evaluate(r, u, a),
                evaluate(r, v, b),
                evaluate(r, u, b) + evaluate(r, v, a),
            ]
            assert max(vals) <= -int(r == first)
        print(
            "Interval",
            a,
            b,
            "verified",
            len(table),
            "rows; independent nodes",
            score_check(u[0]),
            score_check(v[0]),
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
