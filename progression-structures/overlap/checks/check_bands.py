"""Exhaust all numerators on small prime bands with reduced omission counts.

This checks the discrete exchange and arc calculations, including wraparound
at zero. The asymptotic construction uses much larger omission counts.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, prod


def classify(a, retained):
    return max((i for i, group in enumerate(retained, 1)
                for p in group if a % p == 0), default=0)


def arc_union(arcs):
    """Exact length of a finite union on R/Z."""
    endpoints = []
    for center, radius in arcs:
        if 2 * radius >= 1:
            return F(1)
        a, b = center - radius, center + radius
        for i in (-1, 0, 1):
            left, right = max(F(0), a+i), min(F(1), b+i)
            if left < right:
                endpoints.extend(((left, 1), (right, -1)))
    covered = F(0)
    level = 0
    last = F(0)
    for x, jump in sorted(endpoints):
        if level:
            covered += x - last
        level += jump
        assert level >= 0
        last = x
    assert level == 0
    return covered


def run(bands, omissions, outer):
    all_primes = prod(p for g in bands for p in g)
    assert gcd(all_primes, outer) == 1
    options = [tuple(combinations(g, len(g)-omit))
               for g, omit in zip(bands, omissions, strict=True)]
    layers = {}
    for retained in product(*options):
        d = outer * prod(p for group in retained for p in group)
        assert d not in layers
        layers[d] = retained
    groups = defaultdict(list)
    exchanges = 0
    S = F(1, 127)
    for d, retained in layers.items():
        counts = Counter()
        for a in range(d):
            j = classify(a, retained)
            counts[j] += 1
            assert classify((-a) % d, retained) == j
            center, radius = F(a, d), S*(j+1)**3/d**2
            groups[j].append((center, radius))
            if not j:
                continue
            p = next(p for p in retained[j-1] if a % p == 0)
            neighbors = {d}
            for u in set(bands[j-1]) - set(retained[j-1]):
                aa, dd = a // p * u, d // p * u
                assert dd in layers and 0 <= aa < dd <= 2*d
                assert classify(aa, layers[dd]) == j
                assert F(aa, dd) == center
                assert 4*S*(j+1)**3/dd**2 >= radius
                assert dd not in neighbors
                neighbors.add(dd)
                exchanges += 1
            assert len(neighbors) == 1 + omissions[j-1]
        for j in range(len(bands)+1):
            prob = prod((F(p-1, p) for group in retained[j:] for p in group),
                        start=F(1))
            assert sum(counts[i] for i in range(j+1)) == d*prob
    for j, arcs in groups.items():
        count = 1 + (omissions[j-1] if j else 0)
        assert count * arc_union(arcs) <= 8*sum(r for _, r in arcs)
    print(f"outer={outer}, layers={len(layers)}, numerators={sum(layers)}, "
          f"distinct exchanged pairs checked={exchanges}")


if __name__ == "__main__":
    run([(2,), (3,), (5, 7), (11, 13)], [0, 0, 1, 1], 1)
    run([(2,), (3,), (5, 7), (11, 13)], [1, 1, 1, 1], 17)
    run([(2,), (3,), (5, 7), (11, 13), (17, 19, 23, 29, 31)],
        [1, 1, 1, 2, 3], 1)
