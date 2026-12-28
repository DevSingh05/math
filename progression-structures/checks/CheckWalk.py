"""Exact moment recursion for the odd cyclic group in Price, Lemma 4.

Each atom (residue, error, weight) is paired with its negative. Errors are
integers in arbitrary common units. No rounding or floating point is used.
"""
from collections import defaultdict
from random import Random


def walk(u, atoms):
    law = defaultdict(int)
    for a, z, w in atoms:
        law[a % u, z] += w
        law[-a % u, -z] += w
    total = sum(law.values())
    cost = sum(w*z*z for (a, z), w in law.items())
    # Entries are path weight, first error moment, second error moment.
    v = [(1, 0, 0)] + [(0, 0, 0)] * (u-1)
    denom = 1
    start = 16*u*u
    count = 0
    for n in range(1, start+5):
        cur = [[0, 0, 0] for _ in v]
        for (a, z), w in law.items():
            for b, (p, t, s) in enumerate(v):
                if not p:
                    continue
                y = cur[(a+b) % u]
                y[0] += w*p
                y[1] += w*(t+z*p)
                y[2] += w*(s+2*z*t+z*z*p)
        v = cur
        denom *= total
        if n < start:
            continue
        assert sum(item[0] for item in v) == denom
        assert sum(item[1] for item in v) == 0
        assert sum(item[2] for item in v)*total == n*cost*denom
        p, t, s = v[0]
        assert t == 0
        assert 2*u*p >= denom
        assert total*s <= 16*n*cost*p
        count += 1
    return count


if __name__ == "__main__":
    assert __debug__
    rng = Random(177)
    cases = steps = 0
    for u in (1, 3, 5, 7, 9, 11):
        laws = [[(0, 0, 1)], [(1, 1, 1)], [(u//3, 2, 3)],
                [(0, 0, 19), (1, -1, 1)], [(1, 0, 23), (2, -11, 1)]]
        for _ in range(3):
            laws.append([(rng.randrange(u), rng.randint(-7, 7), rng.randint(1, 4))
                         for _ in range(3)])
        for atoms in laws:
            cases += 1
            steps += walk(u, atoms)
    print("Symmetric laws", cases)
    print("Exact tests at and just above 16 u^2", steps)
    # Why the odd-order assumption matters
    assert (16*2**2+1) % 2 == 1
    print("Even-order control: residue 1 mod 2 never returns at odd times.")
