# MathOverflow 488756: literal simulation of the removal process, for pairwise distinct weights.
# Checks that whenever A is unfragmented, A plus one more element is unfragmented,
# for every ordering of the weights on up to 5 elements (4 before, 5 after).
# Usage: python3 check.py        (about a minute; n = 5 runs over all 10! orderings)
import itertools
from collections import Counter

def fragmented(verts, w):
    verts = list(verts)
    while len(verts) >= 2:
        k = len(verts)
        edges = sorted(itertools.combinations(verts, 2), key=lambda e: w[e])
        c = Counter()
        for e in edges[:k - 1]:
            c[e[0]] += 1; c[e[1]] += 1
        s, cnt = c.most_common(1)[0]
        if cnt < k - 1: return False
        verts.remove(s)
    return True   # a single remaining element has no weights; it counts as removed

for n in (3, 4, 5):
    V = list(range(n)); E = list(itertools.combinations(V, 2)); bad = tot = unfr = 0
    for p in itertools.permutations(range(len(E))):
        w = dict(zip(E, p)); tot += 1
        full = fragmented(V, w)
        for x in V:
            if not fragmented([v for v in V if v != x], w):
                unfr += 1
                if full: bad += 1; print("COUNTEREXAMPLE", w, x)
    print(f"{n} elements: {tot} orderings, {unfr} cases with A unfragmented, violations = {bad}")
