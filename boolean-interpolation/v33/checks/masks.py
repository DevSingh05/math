"""Finite checks of the mask rank inequalities and the slice comparison."""
from itertools import product
from fractions import Fraction
from math import comb


def columns(m, d):
    support = [j for j in range(2**m) if j.bit_count() <= d]
    return tuple(sum(1 << i for i, j in enumerate(support) if (x & j) == j)
                 for x in range(2**m))


def rank(vectors):
    basis = {}
    for x in vectors:
        while x:
            pivot = x.bit_length()
            if pivot not in basis:
                basis[pivot] = x
                break
            x ^= basis[pivot]
    return len(basis)


def pair_rank(mask, cols):
    shift = max(cols).bit_length()
    return rank((c if b & 1 else 0) ^ ((c << shift) if b & 2 else 0)
                for b, c in zip(mask, cols))


def check(m, d):
    cols = columns(m, d)
    n = 2**m
    k = sum(comb(m, i) for i in range(d + 1))
    assert k == rank(cols)
    scores = {}
    for a in range(1 << n):
        scores[a] = n * rank(cols[i] for i in range(n) if (a >> i) & 1) - k * a.bit_count()
        assert scores[a] >= 0
    tests = 0
    slices = 0
    setups = [(b, l, columns(m - b, d - l)) for b in range(1, m)
              for l in range(min(b, d) + 1)]
    for mask in product(range(4), repeat=n):
        t = [sum(1 << i for i, z in enumerate(mask) if z == j) for j in (1, 2, 3)]
        active = sum(t)
        cc = [active ^ x for x in t]
        assert cc[0] ^ cc[1] ^ cc[2] == 0
        r = pair_rank(mask, cols)
        diff = n * r - k * active.bit_count()
        assert all(scores[x] + scores[y] <= diff for x, y in zip(t, cc))
        assert sum(scores[y] for y in cc) <= 2 * diff
        tests += 1
        for b, l, small in setups:
            total = sum(pair_rank(mask[a::(1 << b)], small)
                        for a in range(1 << b) if a.bit_count() <= l)
            assert total <= r
            slices += 1
    return tests, slices


if __name__ == '__main__':
    checks = [check(m, d) for m in range(1, 4) for d in range(m + 1)]
    print('Rank tests', sum(x for x, _ in checks))
    print('Slice tests', sum(y for _, y in checks))
    # Squared local multiplier, with exact rational arithmetic.
    local = 0
    for j in range(65):
        k = 1 + Fraction(j, 4)
        for a in product((0, 1), repeat=3):
            ratio = (k + sum(k**(a[i]+a[h]) for i in range(3) for h in range(i+1, 3))) / (k+3)
            assert ratio**2 <= k**sum(a)
            if sum(a) % 2 == 0:
                assert ratio**2 == k**sum(a)
            local += 1
    print('Erasure multiplier tests', local)
