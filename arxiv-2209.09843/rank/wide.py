"""Exact elimination for Wide.md. Python 3 with the adjacent energy verifier."""

import sys
from fractions import Fraction as F
from functools import cmp_to_key, lru_cache
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "energy"))
from powers import CERTS

from verify import verify

ONE = (1, 0, 0)
GEN = (0, 1, 0)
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
        x[h - 1] += Tr * x[h]
        x[h - 2] -= L * x[h]
        x[h - 3] += N * x[h]
    return tuple(x[:3])


def scale(a, n):
    return tuple(c * n for c in a)


def lin(X, indices):
    return add(*(scale(x, i) for x, i in zip(X, indices)))


def tr(a):
    return 3 * a[0] + Tr * a[1] + (Tr**2 - 2 * L) * a[2]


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
        if m**3 - Tr * m**2 + L * m < N:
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


def setup(t, d, e):
    global L, N, Tr
    assert t in (0, 1) and t + 1 <= d <= 3 and 1 <= e <= d - t
    Tr = t
    L, N = d, e
    sign.cache_clear()
    rows.cache_clear()


a = GEN
b = sub(ONE, a)
g = (0, 1, -1)


def weights(z, w, u):
    return (a, b, u, z, w, g, mul(a, z), mul(a, w), mul(u, b), mul(u, z), mul(u, w))


def affine(u):
    return u not in (a, b) and not u[2] and valid(u)


def posrem(W, Y):
    for co, o in enumerate_le(W, Y):
        if valid(o):
            yield co, o


def earlier_u(z):
    for _, u in posrem((a, b, z, g), ONE):
        if not affine(u):
            continue
        for _, w in posrem((a, b, u), sub(ONE, scale(g, 2))):
            yield z, w, u


def earlier_w(z):
    for _, w in posrem((a, b), sub(ONE, scale(g, 2))):
        for _, u in posrem((a, b, z, w, g, mul(a, z), mul(a, w)), ONE):
            if affine(u):
                yield z, w, u


def norm(y):
    return det(y, mul(y, a), mul(mul(y, a), a))


def simultaneous(z):
    # h=u+w, eta=w
    for _, h in posrem((a, b), sub(ONE, scale(g, 2))):
        for _, base in posrem((a, b, z, g, mul(a, z), h), sub(ONE, mul(a, z))):
            # at p+f there is at least one 'a*z'
            # base=u b + a w + extra r u or y w.
            for s in [0, 1]:
                # solve (r+b-a)u=base-ah or (y+a-b)w=base-bh
                r = sub(base, mul((b if s else a), h))
                if r == ZERO:
                    continue
                num = abs(norm(r))
                m = 0
                while (m - 2) ** 3 <= num:
                    d = add(scale(ONE, m), sub(a, b) if s else sub(b, a))
                    D = abs(norm(d))
                    if num % D == 0:
                        # solve on u for either: (b-a + m or -m)u=base-(a + m or 0)h
                        rhs = sub(base, mul(add(a, scale(ONE, m if s else 0)), h))
                        C = 1 - m if s else 1 + m
                        if rhs[2] % 2 == 0:
                            k = -rhs[2] // 2
                            c = (C * k - rhs[1]) // 2
                            u = (c, k, 0)
                            if affine(u) and mul((C, -2, 0), u) == rhs:
                                w = sub(h, u)
                                if valid(w):
                                    yield z, w, u
                    m += 1


def exists(W, rem):
    if rem == ZERO:
        return True
    if sign(rem) < 0:
        return False
    usable = tuple(v for v in W if sign(sub(rem, v)) >= 0)
    if not usable:
        return False
    for j in range(3):
        if rem[j] < 0 and all(x[j] >= 0 for x in usable):
            return False
        if rem[j] > 0 and all(x[j] <= 0 for x in usable):
            return False
    return bool(rows(usable, rem))


def check_tuple(z, w, u, i, j, half, order):
    if Tr == 0:
        # No binary coordinate projection sending 1 and a to one.
        for image in (0, 1):
            last = image - z[0] - z[1]
            if w[0] + w[1] + 2 * last in (0, 1):
                return False
    if Tr == 1 and L == 3 and z == (1, -2, 1) and w == (-1, 0, 2):
        return False  # binary reversal in Wide.md
    if Tr == 1 and order == 2 and sign(sub(a, b)) > 0 and tr(u) + 2 * L + 1 < 0:
        return False  # crossed cubic trace at the common first position
    K = weights(z, w, u)
    d3 = 1 - Tr + 2 * (i - j) + half
    if d3 not in (0, 1, 2):
        return False
    k3 = i + j + half
    y3 = j + int(d3 == 2)
    s3 = int(d3 == 1)
    rem = sub(ONE, lin(K[3:7], (s3, y3, k3, 1)))
    if sign(rem) < 0:
        return False
    ready = False
    for i3, j3, r3 in rows(K[:3], rem):
        if Tr == 0:
            ready = True
            break
        # Here j=0. At 4f PS=i, PW=k3-i+W3, RQ>=r3.
        if not any((i, y3, half, r3, i3, j3)):
            raise AssertionError("missing positive contribution")
        if any((i, y3, half, r3)):
            extra = lin(K[6:9], (i, y3 + half, r3))
            if not exists(K[:6] + K[8:9], sub(ONE, extra)):
                continue
        # When all three prescribed products vanish, 4f might be empty;
        # accept the row without imposing a condition there.
        ready = True
        break
    if not ready:
        return False
    R = [
        r
        for _, _, r in rows((a, b, u), sub(ONE, add(scale(g, 2), w)))
        if order == 0 or order == 1 and r == 0 or order == 2 and r == 1
    ]
    if not any(exists(K[:6], sub(ONE, add(K[6], K[7], scale(K[8], r)))) for r in R):
        return False
    return all(exists(K[:index], sub(ONE, K[index])) for index in (8, 9, 10))


def check_all():
    acc = set()
    for t in (0, 1):
        for d in range(1 + t, 4):
            for e in range(1, d - t + 1):
                setup(t, d, e)
                tally = 0
                initial = set()
                for i, j, half in (
                    [(0, 0, 1), (0, 1, 1)] if t == 0 else [(0, 0, 0), (1, 0, 0)]
                ):
                    z = sub(ONE, add(g, scale(a, i), scale(b, j)))
                    if not valid(z):
                        continue
                    for idx, gen in enumerate((earlier_u, earlier_w, simultaneous)):
                        for Z, w, u in set(gen(z)):
                            initial.add((z, w, u))
                            if check_tuple(z, w, u, i, j, half, idx):
                                key = t, d, e, z, w, u
                                acc.add(key)
                                tally += 1
                print(
                    (t, d, e),
                    "initial",
                    len(initial),
                    "surviving occurrences",
                    tally,
                    flush=True,
                )
    assert acc == {
        (1, 2, 1, (1, -2, 1), (0, -1, 2), (-1, 2, 0)),
        (1, 2, 1, (1, -1, 1), (0, -1, 2), (-1, 2, 0)),
        (1, 2, 1, (1, -1, 1), (1, -2, 2), (-1, 2, 0)),
        (1, 3, 2, (1, -2, 1), (0, -1, 2), (-2, 3, 0)),
    }
    return acc


EXTRA = [
    [11, [1, 1, 1, 0, 0, -1, -1, -1, -1, -1, 0, 0]],
    [10, [1, 1, 1, 0, 0, 0, -1, -1, -1, -1, -1, 0]],
    [11, [1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]],
    [21, [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0]],
    [29, [1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0]],
    [7, [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2, -2]],
    [1, [1, 1, 0, 0, 7, 0, -1, -1, 0, 0, -10, -10]],
]


def close(acc):
    for t, d, e, z, w, u in sorted(acc):
        setup(t, d, e)
        tab = [(1,) + (0,) * 11] + [
            (0, r[1], r[3], r[4], r[0], r[5], r[6], r[7], r[2], r[8], r[9], r[10])
            for r in rows(weights(z, w, u))
        ]
        if d == 3:
            cert = EXTRA
        elif w[0] == 0:
            cert = CERTS[6 if z[1] == -2 else 1]
        else:
            # w is b plus the weight t^9 already covered by Integer.md
            cert = []
            for c, price in CERTS[1]:
                new = list(price)
                for j in (3, 7, 11):
                    new[j] += price[j - 2]
                cert.append([c, new])
            # Summing the two price columns implements the co-located labels.
        verify(4, tab, cert, [(0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0)])
        print(
            "Eliminated",
            t,
            d,
            e,
            z,
            w,
            u,
            "by",
            len(cert),
            "matrices on",
            len(tab),
            "rows",
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    close(check_all())
