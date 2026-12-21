"""Exact orthant tests for integer quadratic difference scores."""

from itertools import combinations, combinations_with_replacement

PAIRS = list(combinations_with_replacement(range(10), 2))
FREE = (1, 2, 3, 4, 6, 7, 8, 9)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def blocks(indices):
    for n in range(1, len(indices) + 1):
        yield from combinations(indices, n)


def adj_positive(A):
    """Determinant and adjugate of a positive-definite integer matrix."""
    N = []
    d = 1
    for k, row in enumerate(A):
        b = row[:k]
        y = [dot(line, b) for line in N]
        e = d * row[k] - dot(b, y)
        if e <= 0:
            return None
        N = [
            [(e * v + u * z) // d for v, z in zip(line, y)] + [-u]
            for line, u in zip(N, y)
        ] + [[-z for z in y] + [d]]
        d = e
    return d, N


def copositive(H):
    """Strict positivity on the nonnegative orthant excluding zero."""
    for s in blocks(FREE):
        j = s[-1]
        t = s[:-1]
        A = [[H[i][k] - H[i][j] - H[j][k] + H[j][j] for k in t] for i in t]
        z = adj_positive(A)
        if not z:
            continue
        d, N = z
        g = [H[i][j] - H[j][j] for i in t]
        x = [-dot(row, g) for row in N]
        if all(a > 0 for a in x) and sum(x) < d and H[j][j] * d + dot(g, x) <= 0:
            return False
    return True


def matrix(c):
    H = [[0] * 10 for _ in range(10)]
    for u, (i, j) in zip(c[10:], PAIRS):
        H[i][j] = H[j][i] = int(u) * (1 + (i == j))
    return H


def verify_score(c, limit=50000):
    """Bound F on all candidate difference rows by exact continuous minima."""
    l = [int(v) for v in c[:10]]
    H = matrix(c)
    assert copositive(H)
    good = []
    for s in blocks(FREE):
        A = [[H[i][j] for j in s] for i in s]
        z = adj_positive(A)
        if z:
            good.append((sum(1 << i for i in s), s, *z))
    seen = 0
    cache = {}

    def visit(mask, value, g):
        nonlocal seen
        seen += 1
        assert seen <= limit
        assert value >= 0
        if mask not in cache:
            cache[mask] = [t[1:] for t in good if t[0] & mask == t[0]]
        worst = 0
        denom = 1
        split = None
        for s, d, N in cache[mask]:
            a = [g[i] for i in s]
            y = [-dot(row, a) for row in N]
            if any(v <= 0 for v in y):
                continue
            score = d * value + dot(a, y)
            if score * denom < worst * d:
                worst, denom = score, d
                split = max((min(4 * u, d) * H[j][j], j) for j, u in zip(s, y))[1]
        if split is None:
            return
        visit(mask ^ (1 << split), value, g)
        visit(
            mask,
            value + 2 * g[split] + H[split][split],
            [a + b for a, b in zip(g, H[split])],
        )

    visit(sum(1 << i for i in FREE), 0, l)
    for j in (0, 5):
        visit(
            sum(1 << i for i in range(6, 10)),
            H[j][j] + 2 * l[j],
            [a + b for a, b in zip(l, H[j])],
        )
    return seen
