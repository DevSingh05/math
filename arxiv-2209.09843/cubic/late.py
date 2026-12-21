"""Arithmetic for TP late cases, first-departure and trace bounds."""

from functools import cmp_to_key
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
from itertools import combinations

# λ=2 → a=t^2 or t^3, t^3+t^2=1.
ONE = (1, 0, 0)
T = (0, 1, 0)
ZERO = (0, 0, 0)


def add(*args):
    return tuple(map(sum, zip(*args))) if args else ZERO


def neg(a):
    return tuple(-x for x in a)


def sub(a, b):
    return add(a, neg(b))


def mul(a, b):
    x = [0] * 5
    for i, c in enumerate(a):
        for j, d in enumerate(b):
            x[i + j] += c * d
    for h in (4, 3):
        x[h - 1] -= x[h]
        x[h - 3] += x[h]
    return tuple(x[:3])


def scale(a, n):
    return tuple(c * n for c in a)


def lin(X, indices):
    return add(*(scale(x, i) for x, i in zip(X, indices)))


def tr(a):
    return 3 * a[0] - a[1] + a[2]


@lru_cache(None)
def sign(a):
    if a == ZERO:
        return 0
    l, r = F(3, 4), F(4, 5)
    while True:
        x = min(a[1] * l, a[1] * r) + min(a[2] * l * l, a[2] * r * r) + a[0]
        y = max(a[1] * l, a[1] * r) + max(a[2] * l * l, a[2] * r * r) + a[0]
        if x > 0:
            return 1
        if y < 0:
            return -1
        m = (l + r) / 2
        if m**3 + m**2 < 1:
            l = m
        else:
            r = m


def valid(x):
    return sign(x) > 0 and sign(sub(ONE, x)) > 0


def independent(a, v):
    return a[1] * v[2] != a[2] * v[1]


def enumerate_le(weights, remainder=ONE):
    if not weights:
        yield (), remainder
        return
    x = weights[0]
    n = 0
    while sign(remainder) >= 0:
        for idx, rem in enumerate_le(weights[1:], remainder):
            yield (n,) + idx, rem
        n += 1
        remainder = sub(remainder, x)


def det(x, y, z):
    return (
        x[0] * (y[1] * z[2] - y[2] * z[1])
        + x[1] * (y[2] * z[0] - y[0] * z[2])
        + x[2] * (y[0] * z[1] - y[1] * z[0])
    )


@lru_cache(None)
def rows(weights, remainder=ONE):
    if len(weights) < 3:
        return [idx for idx, rem in enumerate_le(weights, remainder) if not sign(rem)]
    # Solve three independent coordinates using Cramer's rule, choosing
    # smaller weights for speed. Every comparison is exact.
    order = sorted(
        range(len(weights)),
        key=cmp_to_key(lambda i, j: sign(sub(weights[i], weights[j]))),
    )
    I = next((p for p in combinations(order, 3) if det(*(weights[i] for i in p))), None)
    if I is None:
        return [idx for idx, rem in enumerate_le(weights, remainder) if not sign(rem)]
    J = [i for i in reversed(order) if i not in I]
    x, y, z = [weights[i] for i in I]
    d = det(x, y, z)
    out = []
    for idx, rem in enumerate_le(tuple(weights[i] for i in J), remainder):
        a, b, c = det(rem, y, z), det(x, rem, z), det(x, y, rem)
        if any(q % d or q * d < 0 for q in (a, b, c)):
            continue
        T = [0] * len(order)
        for t, q in zip(I, (a, b, c)):
            T[t] = q // d
        for t, q in zip(J, idx):
            T[t] = q
        assert lin(weights, T) == remainder
        out.append(tuple(T))
    return out


def table(a, b, u, v):
    return (a, b, u, v, mul(a, b), mul(u, b), mul(a, v), mul(u, v))


def late():
    a = mul(T, T)
    for a in (a, sub(ONE, a)):
        b = sub(ONE, a)
        w = mul(a, b)
        for E in (0, 1):
            u = sub(sub(ONE, w), scale(a, E))
            ub = mul(u, b)
            # TP Case III
            for d, c, r in [(1, 0, 0), (1, 0, 1), (0, 1, 0), (0, 0, 1), (0, 1, 2)]:
                k = c + 2 * d
                for (i, j), v in enumerate_le((a, b), sub(ONE, lin((u, w), (r, k)))):
                    if not valid(v) or not independent(a, v):
                        continue
                    R = rows(table(a, b, u, v))
                    if not any(l == 1 and g == z == 0 for _, _, _, _, _, l, g, z in R):
                        continue
                    if not any(
                        l == r + d and g == 1 and z == 0 for _, _, _, _, _, l, g, z in R
                    ):
                        continue
                    yield a, b, u, v, E, "III"
            if E:
                continue
            # TP Case IV
            for (i, j), v in enumerate_le((a, b), sub(ONE, ub)):
                if not valid(v) or not independent(a, v):
                    continue
                R = rows(table(a, b, u, v))
                if not any(
                    k == i + j and (l, g, z) == (0, 1, 0)
                    for _, _, _, _, k, l, g, z in R
                ):
                    continue
                yield a, b, u, v, E, "IV"
            # TP Case V
            for i, j in rows((a, b), sub(ONE, ub)):
                for _, v in enumerate_le((a, b, u, w, ub)):
                    if not valid(v) or not independent(a, v):
                        continue
                    R = rows(table(a, b, u, v))
                    if not any(
                        k == i + j and (l, g, z) == (0, 0, 0)
                        for _, _, _, _, k, l, g, z in R
                    ):
                        continue
                    yield a, b, u, v, E, "V"


def check():
    candidates = set(late())
    assert Counter(x[-1] for x in candidates) == {"III": 10, "V": 8}
    counts = Counter()
    before = set()
    for a, b, u, v, E, case in candidates:
        R = rows(table(a, b, u, v))
        if not all(any(q) for q in zip(*R)):
            continue
        # First P,Q discrepancy below 2f. The row at 2f+e has k=2
        # and the row at 3f+e has ell=r+1 and no z.
        for i, j, r, y, k, l, g, z in R:
            if k == 2 and l == g == z == 0:
                assert not any(
                    new_l == r + 1 and new_z == 0 for *_, new_l, new_g, new_z in R
                )
        counts[(case, E)] += 1
        if E:
            continue  # i_2f=0 by absence of these discrepancies.
        # At 3f must have k=0,ell=1,g=z=0.
        rows3 = [row for row in R if row[4:] == (0, 1, 0, 0)]
        if not rows3:
            continue
        assert tr(a) == 2 and rows3 == [(0, 1, 0, 0, 0, 1, 0, 0)]
        before.add((case, v))
        # For q>3f use each actual row below q.
        no_v = {row for row in R if row[3] == row[6] == row[7] == 0}
        assert no_v == {
            (1, 1, 0, 0, 0, 0, 0, 0),
            (0, 1, 0, 0, 0, 1, 0, 0),
            (0, 0, 1, 0, 1, 0, 0, 0),
        }
        # In V there is no k>=2 before g or z can occur.
        assert all(k <= 1 or g > 0 or z > 0 for *_, k, l, g, z in R)
        # q>4f forces a row with ell=2,g=z=0.
        assert not any(row[5:] == (2, 0, 0) for row in R)
        # At q one y and no g,z. We must have k=1,ell=0 by the
        # shift and the rows below q, allowing q=4f as well.
        rq = [row for row in R if row[3] == 1 and row[6:] == (0, 0)]
        assert rq and all(r == 0 and k == 1 for i, j, r, y, k, l, g, z in rq)
        eligible = [(i, j) for i, j, r, y, k, l, g, z in rq if l == 0]
        assert eligible
        counts_q = {i + j for i, j in eligible}
        counts_next = {k for *_, k, l, g, z in R if g == 1 and z == 0}
        assert (counts_q, counts_next) == {
            T: ({0}, {1}),
            (-1, 1, 1): ({1}, {0}),
            (0, 1, -1): ({1}, {2, 3}),
        }[v]
        # At q+f we must have g=1,z=0,k=i_q+j_q.
        assert not any(
            k == i + j and g == 1 and z == 0
            for i, j in eligible
            for _, _, _, _, k, _, g, z in R
        )
    assert counts == {("III", 1): 5, ("III", 0): 5, ("V", 0): 3}
    assert before == {
        (case, v) for case in ("III", "V") for v in [T, (-1, 1, 1), (0, 1, -1)]
    }
    return len(candidates), sum(counts.values()), len(before)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print("Cubic late cases, candidates, cell-complete, before final shifts:", check())
