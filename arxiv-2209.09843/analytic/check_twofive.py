"""Exact finite checks for TwoFive.md. Run python3 -B check_twofive.py."""

import json
from functools import lru_cache
from itertools import combinations, product
from math import gcd
from pathlib import Path

import check_cone
from integer_quad import PAIRS, verify_score

# A tuple denotes x+y*a+z*a^2, where a^3=1-a.
ZERO, ONE, A, B, T = (0, 0, 0), (1, 0, 0), (0, 1, 0), (1, -1, 0), (0, 1, -1)


def subtract(x, y, count=1):
    return tuple(i - count * j for i, j in zip(x, y))


def times_a(x):
    i, j, k = x
    return k, i - k, j


# The lower bound uses the correct endpoint in each coordinate separately.
den = 10**10
lo = 6823278038
assert lo**3 + lo * den**2 < den**3 < (lo + 1) ** 3 + (lo + 1) * den**2


def lower(x):
    i, j, k = x
    return i * den**2 + j * den * (lo + (j < 0)) + k * (lo + (k < 0)) ** 2


def positive(x):
    if x == ZERO:
        return False
    assert lower(x) > 0 or lower(subtract(ZERO, x)) > 0
    return lower(x) > 0


def budgets(weights, remainder):
    """Enumerate all nonnegative counts with nonnegative remainder."""
    if remainder != ZERO and not positive(remainder):
        return
    if not weights:
        yield (), remainder
        return
    v = weights[0]
    assert positive(v)
    n = 0
    while remainder == ZERO or positive(remainder):
        for tail, z in budgets(weights[1:], remainder):
            yield (n,) + tail, z
        remainder = subtract(remainder, v)
        n += 1


def det(a, b, c):
    return sum(a[i] * (b[i - 2] * c[i - 1] - b[i - 1] * c[i - 2]) for i in range(3))


@lru_cache(None)
def rows(weights, target):
    """Enumerate the free counts, solving three independent columns exactly."""
    indices = sorted(range(len(weights)), key=lambda i: lower(weights[i]))
    dep = next(
        (p for p in combinations(indices, 3) if det(*(weights[i] for i in p))), None
    )
    if dep is None:
        return tuple(r for r, z in budgets(weights, target) if z == ZERO)
    x, y, z = (weights[i] for i in dep)
    denom = det(x, y, z)
    free = tuple(i for i in reversed(indices) if i not in dep)
    answer = []
    for counts, m in budgets(tuple(weights[i] for i in free), target):
        numer = det(m, y, z), det(x, m, z), det(x, y, m)
        if any(t % denom or t * denom < 0 for t in numer):
            continue
        row = [0] * len(weights)
        for i, t in zip(dep, numer):
            row[i] = t // denom
        for i, t in zip(free, counts):
            row[i] = t
        assert all(
            sum(v * w[i] for v, w in zip(row, weights)) == target[i] for i in range(3)
        )
        answer.append(tuple(row))
    return tuple(answer)


def eligible(d):
    """The fifth value must violate both the projection and the cone."""
    x, y, z = d
    return (
        positive(d)
        and positive(subtract(ONE, d))
        and sum(d) not in (0, 1)
        and (z < 0 or 3 * x + 2 * y + z < 0)
    )


def table(c, d, e):
    return rows((A, B, c, d, e, T, times_a(c), times_a(d), times_a(e)), ONE)


def first_rows(c):
    """For c in {1-ab,a^2,b^2}, use the rows q,3f,3f+w and q+f."""
    for u in (0, 1):
        e = subtract(subtract(ONE, T, 2), B, u)
        ac, ae = times_a(c), times_a(e)
        other = A, B, c, e, T
        assert not rows(other, subtract(subtract(ONE, ac), ae))
        # Phase 0: M<q<3f. 1: q=3f. 2: 3f<q<3f+w. 3: q=3f+w.
        for phase, pr, ps in ((0, 0, 0), (1, 1, 0), (2, 0, 0), (2, 1, 0), (3, 1, 1)):
            residual = subtract(subtract(ONE, ac, pr), ae, ps)
            for counts, d in budgets(other, residual):
                if not eligible(d):
                    continue
                R = table(c, d, e)
                if not any(
                    r[6:] == (1, 0, 0) and (phase == 0 or r[3] == int(phase == 1))
                    for r in R
                ):
                    continue
                if not any(r[6:] == (1, 0, 1) and (phase < 3 or r[3] == 1) for r in R):
                    continue
                if not any(r[7] == 1 for r in R):
                    continue
                yield u, phase, d


def large():
    cases = []
    for j in (0, 1):
        c = subtract(subtract(ONE, T), B, j)
        for u, phase, d in sorted(set(first_rows(c))):
            cases.append((j, u, phase, d))
            e = subtract(subtract(ONE, T, 2), B, u)
            R = table(c, d, e)
            for pj, uq, ur, ud, us, pq, pr, pd, ps in R:
                assert us + ud <= 1 and pd <= 1
                assert bool(ud) == bool(ps + pd)
            print("Crossing case", j, u, phase, d, len(R), "rows")
    assert cases == [
        (0, 1, 3, (-2, 1, 3)),
        (1, 0, 3, (-2, 1, 3)),
        (1, 1, 3, (-2, 1, 3)),
    ]


def square():
    c = (1, -2, 1)
    cases = sorted(set(first_rows(c)))
    assert len(cases) == 18
    assert all(u == 1 and phase >= 1 for u, phase, d in cases)
    kept = []
    for _, phase, d in cases:
        R = table(c, d, (0, -1, 2))
        y = [r for r in R if r[6:] == (1, 0, 1)]
        available = {r[7] for r in R}
        if not any(r[3] + int(phase == 1) in available for r in y):
            continue
        kept.append((phase, d))
    assert len(kept) == 13 and all(phase >= 2 for phase, d in kept)
    final = []
    for phase, d in kept:
        R = table(c, d, (0, -1, 2))
        y = [r for r in R if r[6:] == (1, 0, 1)]
        z = [r for r in R if r[6] and not r[7] and r[8]]
        n = [r for r in R if not r[7] and r[8] == 3]
        if not n:
            continue
        assert phase == 3
        least = sum(min(r[3] for r in group) for group in (y, z, n))
        most = max(available[7] for available in R)
        assert most < least
        final.append((d, least, most))
    assert len(final) == 3
    print("Square case:", len(cases), len(kept), final)


def first_before_square(c, e):
    """q=2f+t before the second change contributes to (W-1)^2."""
    for X, L, J, Y, L0, J0 in product(range(2), repeat=6):
        if J > min(X, L) or Y > X or J0 > L0:
            continue
        k = 2 * X - L + L0
        if k < 0:
            continue
        for (i, j, r, s), d in budgets((A, B, c, e), subtract(ONE, T, k)):
            if not eligible(d) or r > L + L0 - J - J0:
                continue
            if d[2] == 2 * Y - J + J0:
                yield d, k


def small():
    c = (-1, 1, 1)
    early = []
    negative = []
    for u in (0, 1):
        e = subtract(subtract(ONE, T, 2), B, u)
        for d, k in sorted(set(first_before_square(c, e))):
            early.append((u, d, k))
            R = table(c, d, e)
            assert all(r[8] < 3 for r in R)
            assert all(r[5] >= 2 for r in R if r[4] and not any(r[6:]))
        for J, L in product(range(2), repeat=2):
            if J > L:
                continue
            for (_, _, _, s), d in budgets((A, B, c, e), subtract(ONE, T, 1 - L)):
                if s and eligible(d) and d[2] == -1 - J:
                    negative.append((u, d))
    assert early == [(1, (2, -2, -1), 2)]
    assert sorted(set(negative)) == [(1, (1, 0, -2))]
    print("Earlier and negative change checks:", early, negative)

    # At 3f+v+w there are three copies of ae and no ac or ad.
    e = (0, -1, 2)
    ac, ae = times_a(c), times_a(e)
    residual = subtract(ONE, ae, 3)
    trials = []
    for row, rem in budgets((A, B, c, e, T), residual):
        assert rem != ZERO
        for count in range(1, gcd(*rem) + 1):
            if gcd(*rem) % count:
                continue
            d = tuple(a // count for a in rem)
            if not eligible(d) or sum(d) < 2:
                continue
            trials.append((row, d))
            assert not rows((A, B, c, d, e, T, ac, ae), subtract(ONE, times_a(d)))
    print("Positive change residuals:", len(trials))
    d = (0, 3, -4)
    assert not rows((A, B, c, d, e, T), subtract(subtract(ONE, times_a(d)), ae))
    print("No boundary row at 4f.")


def crossed_value(coeff, r):
    v = sum(c * x for c, x in zip(coeff, r))
    for c, (i, j) in zip(coeff[10:], PAIRS):
        u = 5 * (i // 5) + j % 5
        w = 5 * (j // 5) + i % 5
        v += c * r[u] * r[w]
    return v


def rank_value(lam, r, endpoint):
    return sum(
        lam[i] * ((10 - endpoint) * r[i + 5] - endpoint * r[i]) for i in range(5)
    )


def row_table():
    c, d, e = (-1, 1, 1), (1, 0, -2), (0, -1, 2)
    labels = [ONE, B, c, d, e]
    weights = labels + [times_a(w) for w in labels]
    table = [(1,) + (0,) * 9] + [(0,) + r for r in rows(tuple(weights[1:]), ONE)]
    assert len(table) == 123
    return table


def last():
    table = row_table()
    forced = (0, 1, 0, 0, 0, 1, 0, 0, 0, 0)
    assert forced in table
    cert = json.loads(Path(__file__).with_name("last.json").read_text())
    end = 0
    for a, b, proof in cert:
        assert type(a) is type(b) is int and a == end and a < b <= 10
        end = b
        nodes = []
        for c, lam in proof:
            assert len(c) == 65 and len(lam) == 5
            assert all(type(x) is int for x in c + lam)
            nodes.append(verify_score(c))
        (c0, lam0), (c1, lam1) = proof
        for r in table:
            g0 = 10 * crossed_value(c0, r)
            g1 = 10 * crossed_value(c1, r)
            bern = (
                g0 + rank_value(lam0, r, a),
                g0 + g1 + rank_value(lam0, r, b) + rank_value(lam1, r, a),
                g1 + rank_value(lam1, r, b),
            )
            assert max(bern) <= 0
            if r == forced:
                assert max(bern) < 0
        print((a, b), len(table), "sum rows, integer search nodes", nodes)
    assert end == 10


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    check_cone.main()
    large()
    square()
    small()
    last()
