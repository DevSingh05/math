"""Enumerate the frequencies in Theorem 7 for small lengths (Python 3.10+).

The first count uses all possible edge assignments. The second uses
subspace arrangements and the count of forms with prescribed radical.
All calculations compare integer numerators with denominator 2^binom(N,2).
"""
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import prod

if not __debug__:
    raise SystemExit("Run without -O to enable verification.")


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def kernels(N):
    """Take the diagonal to be the parity of the incident edge bits."""
    edges = list(combinations(range(N), 2))
    for mask in range(1 << len(edges)):
        rows = [0] * N
        for d, (i, j) in enumerate(edges):
            if (mask >> d) & 1:
                pair = (1 << i) | (1 << j)
                rows[i] ^= pair
                rows[j] ^= pair
        yield [x for x in range(1 << N)
               if not any((row & x).bit_count() & 1 for row in rows)]


def observed(lengths, all_kernels):
    masks = [0]
    start = 0
    for size in lengths:
        block = ((1 << size) - 1) << start
        masks += [mask | block for mask in masks]
        start += size
    result = Counter()
    for K in all_kernels:
        W = [x for x in K if x < (1 << start)]
        R = tuple(rank(x & mask for x in W) for mask in masks)
        u = len(K).bit_length() - len(W).bit_length()
        result[R, u] += 1
    return result


@cache
def spaces(k):
    result = {frozenset([0])}
    for _ in range(k):
        result |= {frozenset(V.union(x ^ v for v in V))
                   for V in result for x in range(1 << k)}
    return result


def surjections(n, b):
    return prod(2**n - 2**j for j in range(b))


def gauss(n, d):
    return surjections(n, d) // surjections(d, d)


@cache
def nonsingular(n):
    return 2**(n*(n+1)//2) - sum(gauss(n, d) * nonsingular(n-d)
                                  for d in range(1, n+1))


@cache
def profiles(lengths):
    """Count all spanning arrangements of every feasible total dimension."""
    result = Counter()
    for k in range(sum(lengths) + 1):
        choices = [[V for V in spaces(k) if len(V) <= 2**size] for size in lengths]
        for vs in product(*choices):
            if rank(x for V in vs for x in V) != k:
                continue
            R = tuple(rank(x for i, V in enumerate(vs) if (mask >> i) & 1
                           for x in V) for mask in range(1 << len(vs)))
            result[R] += 1
    return result


def predicted(lengths, h):
    n = sum(lengths)
    result = Counter()
    for R, arrangements in profiles(lengths).items():
        k = R[-1]
        numerator = arrangements * prod(surjections(size, R[1 << i])
                                        for i, size in enumerate(lengths))
        denominator = surjections(k, k)
        if h == 0:
            occupied = sum(1 << i for i, size in enumerate(lengths) if size)
            chi = sum((-1)**J.bit_count() * 2**(k-r)
                      for J, r in enumerate(R) if (J & occupied) == J)
            numerator *= chi
            denominator *= prod(2**size - 1 for size in lengths if size)
        for u in (range(1, h+1) if h else [0]):
            lifts = gauss(h-1, u-1) * 2**((u-1)*(n-k)) if h else 1
            count = numerator * lifts * nonsingular(n+h-k-u)
            assert count % denominator == 0
            if count:
                result[R, u] = count // denominator
    return result


if __name__ == "__main__":
    cases = count = 0
    for N in range(1, 7):
        all_kernels = list(kernels(N))
        for lengths in [(0,), (1,), (1, 1), (1, 1, 1), (1, 2), (2, 2),
                        (1, 2, 1), (1, 1, 0), (1, 1, 1, 1)]:
            h = N - sum(lengths)
            if h < 0:
                continue
            actual = observed(lengths, all_kernels)
            expected = predicted(lengths, h)
            assert actual == expected, (lengths, h, actual - expected, expected - actual)
            assert sum(actual.values()) == 2**(N*(N-1)//2)
            cases += 1
            count += len(actual)
    print(cases, "block configurations and", count, "positive coefficients checked.")
