"""Finite checks and length counts for the Fibonacci container.

Use Python 3.10 or later with assertions enabled.
"""
from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import factorial


def standard(word):
    order = sorted(word)
    return tuple(order.index(x) + 1 for x in word)


def deletions(word):
    for i in range(len(word)):
        yield standard(word[:i] + word[i + 1:])


def feasible(p, s):
    """Search all schedules, including pushes before a possible bypass."""
    @lru_cache(None)
    def visit(k, held, i):
        if i == len(p):
            return not held and k == len(p) + 1
        if p[i] in held[:s]:
            j = held.index(p[i])
            if visit(k, held[:j] + held[j + 1:], i + 1):
                return True
        if k > len(p):
            return False
        if p[i] == k and visit(k + 1, held, i + 1):
            return True
        if visit(k + 1, (k,) + held, i):
            return True
        if held and held[0] == max(held):
            return visit(k + 1, held[:1] + (k,) + held[1:], i)
        return False
    return visit(1, (), 0)


def family(p, s):
    n = len(p)
    if n == s + 3:
        if p[:2] == (n, 1):
            return 'A'
        if p[:3] == (n, 2, 1):
            return 'B1'
    if n == s + 4 and 4 <= p[0] <= s + 2 and p[1:4] == (2, n, 1):
        return 'B2'
    t = 2*s + 3 - n
    if not 1 <= t <= s - 1 or p[:2] != (s + 2, 1):
        return ''
    j = p.index(n)
    if p[-s-1] != 2 or 3 not in p[-s:] or j >= n - s - 1:
        return ''
    if not all(4 <= x <= s + 1 for x in p[2:n-s-1] if x != n):
        return ''
    forced = set()
    for i in range(n-s-2, j, -1):
        x = p[i]
        bigger = sum(y > x for y in p[i+1:])
        if bigger > s:
            return ''
        if bigger == s:
            if x+1 in forced or x+1 not in p[i+1:]:
                return ''
            forced.add(x)
    return 'C'


def count_c(s, t):
    weights = Counter({(0, t, 0): 1})
    for _ in range(s-2):
        more = Counter()
        for (v, d, f), weight in weights.items():
            more[v, d, 0] += weight
            if d > 1:
                more[v, d-1, 1] += weight
            more[v+1, d, 1] += weight * min(v+1, d)
            if f and v >= d:
                more[v+1, d, 0] += weight
        weights = more
    return factorial(s) * sum(a * factorial(s-1-t-v)
                              for (v, d, f), a in weights.items() if d == 1)


def counts(s):
    assert s >= 2
    result = {s+3: factorial(s+1) + factorial(s)}
    for t in range(1, s):
        result[2*s+3-t] = count_c(s, t)
    result[s+4] += (s-1) * factorial(s)
    return dict(sorted(result.items()))


def test(s, n):
    seen = Counter()
    widths = []
    for p in permutations(range(1, n+1)):
        kind = family(p, s)
        minimal = not feasible(p, s) and all(feasible(q, s) for q in deletions(p))
        assert minimal == bool(kind), (s, p, kind, minimal)
        if minimal:
            seen[kind] += 1
            widths.append(1 + max(x-i for i, x in enumerate(p, 1)))
    assert sum(seen.values()) == counts(s).get(n, 0)
    if widths:
        assert max(widths) == (n if n == s+3 else n-2)
    print(s, n, dict(seen), 'width', max(widths, default=0))


if __name__ == '__main__':
    for s in range(2, 10):
        print(s, counts(s))
    for s in (2, 3, 4):
        for n in range(1, 9):
            test(s, n)
