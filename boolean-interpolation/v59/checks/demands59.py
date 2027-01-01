"""Exact small-cube checks for the grouped demand and scalar sampling bounds."""

from itertools import product
from math import comb
from random import Random

if not __debug__:
    raise RuntimeError("Assertions required")

DEN = 4


def rank(rows):
    pivots = {}
    for v in rows:
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def columns(n, j):
    mons = [i for i in range(1 << n) if i.bit_count() <= j]
    return [sum(1 << k for k, m in enumerate(mons) if (x & m) == m)
            for x in range(1 << n)], len(mons)


def all_ranks(cols, width, imposed):
    def rows(q):
        for c, test in zip(cols, q):
            if test in (1, 4):
                yield c
            if test in (2, 4):
                yield c << width
            if test == 3:
                yield c ^ (c << width)
    choices = [(t,) if t else range(5) for t in imposed]
    return {q: rank(rows(q)) for q in product(*choices)}


def conditional(p, ranks):
    return {tuple(q[i] for i, test in enumerate(p) if not test): r - ranks[p]
            for q, r in ranks.items()
            if all(t == 0 or q[i] == t for i, t in enumerate(p))}


def group_stats(r):
    sites = range(len(next(iter(r))))
    rank_by_shape = {}
    groups = {}
    for q, val in r.items():
        d = tuple((0, 1, 1, 1, 2)[t] for t in q)
        rank_by_shape[d] = max(rank_by_shape.get(d, 0), val)
        if 1 not in d:
            groups[tuple(i for i in sites if d[i])] = val
    z = {}
    for d, mx in rank_by_shape.items():
        z[d] = max(sum(d[i] for i in sub) - v for sub, v in groups.items())
        assert sum(d) - mx == z[d]
    return z, groups


def demand_check(r, z, groups, budgets, n, j):
    size = 1 << n
    b = [v for _, v in budgets]
    a = [max(u, v - DEN) for u, v in budgets]
    rewards = [(0, u, u, u, v) for u, v in budgets]
    probs = [(DEN - v + u, v - 2 * u, u) for u, v in zip(a, b)]
    defect = max(sum(pay[t] for pay, t in zip(rewards, q)) - DEN * val
                 for q, val in r.items())
    expected = 0
    for d, val in z.items():
        weight = 1
        for i, t in enumerate(d):
            weight *= probs[i][t]
        expected += weight * val
    scale = DEN ** len(b)
    gap = DEN * expected - defect * scale
    assert 0 <= gap
    assert gap * size <= 4 * (size - 1) * comb(n - 1, j) * DEN * scale
    whole_only = max(sum(b[i] for i in sub) - DEN * val for sub, val in groups.items())
    assert whole_only <= defect
    return int(gap > 0), int(whole_only < defect)


def pairs():
    budget_grid = [(a, b) for b in range(2 * DEN + 1) for a in range(b // 2 + 1)]
    rng = Random(5917)
    for n in (1, 2, 3):
        size = 1 << n
        for j in range(n):
            cols, width = columns(n, j)
            num = gaps = omitted = 0
            if n <= 2:
                ranks = all_ranks(cols, width, [0] * size)
                ps = list(ranks)
            else:
                ps = [tuple(rng.randrange(5) for _ in range(size)) for _ in range(60)]
            for p in ps:
                if n == 3:
                    ranks = all_ranks(cols, width, p)
                r = conditional(p, ranks)
                z, groups = group_stats(r)
                k = p.count(0)
                if n == 1:
                    cases = product(budget_grid, repeat=k)
                elif n == 2:
                    cases = product([(0, 0), (0, 2), (1, 2), (1, 4), (2, 4),
                                     (0, 5), (2, 6), (4, 8)], repeat=k)
                else:
                    cases = [tuple(rng.choice(budget_grid) for _ in range(k))
                             for _ in range(40)]
                for budget in cases:
                    g, o = demand_check(r, z, groups, budget, n, j)
                    num += 1
                    gaps += g
                    omitted += o
            print("pairs", n, j, "cases", num, "positive sampling gap", gaps,
                  "strictly stronger than deterministic grouped tests", omitted)


def scalar():
    for n in (1, 2, 3):
        size = 1 << n
        for j in range(n):
            cols, width = columns(n, j)
            r = [rank([cols[i] for i in range(size) if sub >> i & 1])
                 for sub in range(1 << size)]
            num = gaps = 0
            for p in product(range(3), repeat=size):
                L = min(2 * v + sum(weight for i, weight in enumerate(p) if not (s >> i & 1))
                        for s, v in enumerate(r))
                varying = [i for i, weight in enumerate(p) if weight == 1]
                certain = sum(1 << i for i, weight in enumerate(p) if weight == 2)
                expected = sum(r[certain + sum(bit << i for bit, i in zip(bits, varying))]
                               for bits in product(range(2), repeat=len(varying)))
                scale = 1 << len(varying)
                loss = L * scale - 2 * expected
                assert 0 <= loss
                assert loss * size * width <= (size - 1) * comb(n - 1, j) * L * scale
                num += 1
                gaps += loss > 0
            print("scalar", n, j, "cases", num, "positive sampling gap", gaps)


if __name__ == "__main__":
    pairs()
    scalar()
