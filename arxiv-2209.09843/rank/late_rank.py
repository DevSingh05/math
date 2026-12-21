"""Late rank-two branch in LateRank.md. Python 3, integer and rational operations only."""

from functools import cmp_to_key
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations


ONE = (1, 0, 0)
a = (0, 1, 0)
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
        x[h - 1] += x[h]
        x[h - 2] -= L * x[h]
        x[h - 3] += N * x[h]
    return tuple(x[:3])


def scale(a, n):
    return tuple(c * n for c in a)


def lin(X, indices):
    return add(*(scale(x, i) for x, i in zip(X, indices)))


@lru_cache(None)
def sign(a):
    if a == ZERO:
        return 0
    l, r = F(0), F(1)
    while True:
        x = min(a[1] * l, a[1] * r) + min(a[2] * l * l, a[2] * r * r) + a[0]
        y = max(a[1] * l, a[1] * r) + max(a[2] * l * l, a[2] * r * r) + a[0]
        if x > 0:
            return 1
        if y < 0:
            return -1
        m = (l + r) / 2
        if m**3 - m**2 + L * m < N:
            l = m
        else:
            r = m


def valid(x):
    return sign(x) > 0 and sign(sub(ONE, x)) > 0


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


b = sub(ONE, a)
g = (0, 1, -1)  # ab


def setup(d, e):
    global L, N
    L, N = d, e
    sign.cache_clear()
    rows.cache_clear()
    assert 1 <= N <= L - 1 and L in (2, 3)
    # x^3-x^2+Lx-N is strictly increasing and has opposite signs at 0,1.
    # A rational root would be an integer, so this cubic is irreducible.
    assert mul(a, b) == g


def cases(t):
    beta = sub(sub(ONE, g), scale(a, t))
    assert valid(beta)
    for v in (-t, 1 - t):
        for h in range(-4, 5):
            eta = (h, -2 - v, 2)
            if not valid(eta):
                continue
            earlier = (a, b, beta, eta, g, mul(a, beta), mul(a, eta))
            for _, u in enumerate_le(earlier):
                if valid(u) and not u[2] and u not in (a, b):
                    yield beta, eta, u, v


def weights(beta, eta, u):
    return (
        a,
        b,
        u,
        beta,
        eta,
        g,
        mul(a, beta),
        mul(a, eta),
        mul(u, b),
        mul(u, beta),
        mul(u, eta),
    )


def prefix(t, v, all_rows):
    # Counts: PJ, FQ, RJ, FS, FW, PQ, PS, PW, RQ, RS, RW.
    for third in all_rows:
        i, j, r, s, y = third[:5]
        if third[5:] != (t, 1, 0, 0, 0, 0) or s != 0 or y != t:
            continue
        if not any((i + j, t, y, r)):
            raise AssertionError("Need an interior contribution in row four")
        for fourth in all_rows:
            if fourth[5:] != (i + j, t, y, r, 0, 0):
                continue
            for q3 in range(min(1 - y, j) + 1):
                d4 = 2 * (q3 + y * v) + t * t - 1 + L + t
                if d4 not in (0, 1, 2):
                    continue
                if d4 == 1 and not fourth[3]:
                    continue
                if d4 == 2 and not fourth[4]:
                    continue
                yield third, fourth, d4


def classify():
    seen = set()
    for d, e, t in [(2, 1, 0), (2, 1, 1), (3, 1, 0), (3, 2, 0)]:
        setup(d, e)
        tab = set(cases(t))
        covered = 0
        kept = 0
        for beta, eta, u, v in tab:
            K = weights(beta, eta, u)
            all_rows = rows(K)
            # Every positive product occurs in at least one sum.
            if not all(any(R[i] for R in all_rows) for i in range(11)):
                continue
            covered += 1
            for third, fourth, d4 in prefix(t, v, all_rows):
                kept += 1
                key = (L, N, t, v, u, eta)
                seen.add(key)
                if L == 3:
                    assert t == 0 and d4 == 2 and third[0] == 2
                    # At five there must be at least two a*beta and one a*eta.
                    assert not any(R[6] >= 2 and R[7] for R in all_rows)
                elif t == 0:
                    # This case is excluded by binary reversal in the text.
                    assert beta == (1, -1, 1) and eta == (1, -2, 2)
                    assert u == (-1, 2, 0)
                else:
                    assert beta == (1, -2, 1) and eta == (0, -1, 2)
                    assert u == (-1, 2, 0) and d4 == 1
                    i = third[0]
                    assert i in (0, 1)
                    assert third[:5] == (i, 1 - i, 1 - i, 0, 1)
                    assert fourth[:5] == (0, 0, 2 + i, 1, 1 - i)
                    candidates = []
                    for fifth in all_rows:
                        if (
                            fifth[6:8] != (1 + i, 2 - i)
                            or fifth[8] < 2 + i
                            or fifth[9:] != (1 - i, 0)
                        ):
                            continue
                        candidates.append(fifth)
                        _, _, _, s, y, k = fifth[:6]
                        assert not any(
                            R[6:8] == (s + 1, y + i + k) and R[9:] == (2 + i, 1 - i)
                            for R in all_rows
                        )
                    assert len(candidates) == 4 - i
        print(
            (d, e, t), "weights, covered, compatible prefixes:", len(tab), covered, kept
        )
    assert seen == {
        (2, 1, 0, 0, (-1, 2, 0), (1, -2, 2)),
        (2, 1, 1, -1, (-1, 2, 0), (0, -1, 2)),
        (3, 1, 0, 1, (1, -2, 0), (1, -3, 2)),
        (3, 1, 0, 0, (1, -2, 0), (1, -2, 2)),
    }
    print("All finite exclusions passed. The first family needs the reversal argument.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    classify()
