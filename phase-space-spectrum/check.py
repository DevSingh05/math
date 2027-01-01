"""Finite tests only. The limiting statements use the proofs in the paper."""
from fractions import Fraction as F
from itertools import product
from math import floor


def surviving_ends():
    tests = 0
    # All candidate sets containing at least two persistent words.
    # Every earlier list is a superset of the final one.
    for n in range(2, 9):
        for states in product(range(3), repeat=n):
            final = [i for i, x in enumerate(states) if x == 2]
            if len(final) < 2:
                continue
            early = [i for i, x in enumerate(states) if x]
            assert early[0] != final[-1] and early[-1] != final[0]
            tests += 1
    return tests


def signed_grid():
    tests = 0
    for n in range(6):
        for x, y in product((F(j, 32) for j in range(-33, 34)), repeat=2):
            k = floor(2**n*x)
            assert F(k, 2**n) <= x < F(k+1, 2**n)
            for m in range(n+1):
                assert k//2**(n-m) == floor(2**m*x)
            if abs(x-y) < F(1, 2**n):
                assert abs(floor(2**n*y)-k) <= 1
            tests += 1
    return tests


def sections():
    # Two charts on a scalar grid of four values, two transverse cells.
    # The atom weights of theta in the two charts may overlap in projection.
    # Each column has two entries, each a multiple of 1/4.
    tests = 0
    patterns = [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (0, 2)]
    columns = [p+q for p, q in product(patterns, repeat=2) if sum(p+q) >= 2]
    for a, b in product(columns, repeat=2):
        weights = [a, b, b, a]
        for threshold in (1, 2, 3):
            # A single scalar value weighs 1/4, a transverse cell weighs 1/2.
            # With chart weight v/16, the ratio to product volume is v/2.
            eps = F(threshold, 2)
            marked = [[v < threshold for v in col] for col in weights]
            cost = [sum(F(col[j], 16) for col in weights
                        for j in (2*i, 2*i+1) if col[j] < threshold) for i in range(2)]
            assert max(cost) <= eps
            for delta in (F(1, 8), F(1, 4), F(3, 8)):
                bad = sum(sum(not v for v in row)*F(1, 2) < delta for row in marked)
                # c=1/2 and C=1, so (c-C delta) times bad mass is charged.
                assert (F(1, 2)-delta)*F(bad, 4) <= sum(cost)
                tests += 1
    return tests


def blocks():
    tests = 0
    for p in range(65):
        r = F(p, 64)
        free = 0
        for n in range(1, 513):
            if n == 3:
                free += 1
            if n > 3:
                free += floor((n-3)*r)-floor((n-4)*r)
            assert abs(free - n*r) <= 3
            assert 0 <= free <= n
            tests += 1
    return tests


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without Python optimization.')
    for suite in (surviving_ends, signed_grid, sections, blocks):
        print(suite.__name__, suite())
