"""Exact finite checks for the deterministic affine-tree estimates.

All sample ranks come from Gaussian elimination of actual Boolean evaluations.
The tests use integer and rational arithmetic and require only standard Python.
"""

from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial
from random import Random


def positions(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def echelon(rows):
    pivots = {}
    for v in rows:
        while v:
            p = v & -v
            if p not in pivots:
                pivots[p] = v
                break
            v ^= pivots[p]
    return pivots


@lru_cache(None)
def coordinates(r):
    labels = sorted(range(1 << r), key=int.bit_count)
    rows = [sum(1 << i for i, u in enumerate(labels) if u & x == u)
            for x in range(1 << r)]
    blocks = [sum(1 << i for i, u in enumerate(labels) if u.bit_count() == j)
              for j in range(r+1)]
    return labels, rows, blocks


def tops(r, S):
    labels, rows, blocks = coordinates(r)
    pivots = echelon(rows[i] for i in positions(S))
    basis = [[] for _ in blocks]
    for p, v in pivots.items():
        j = labels[p.bit_length()-1].bit_count()
        basis[j].append(v & blocks[j])
    return basis


def inc(r, S):
    return tuple(map(len, tops(r, S)))


def span(basis):
    items = {0}
    for v in basis:
        items |= {v ^ w for w in items}
    return frozenset(items)


def translate(S, a):
    return sum(1 << (i ^ a) for i in positions(S))


@lru_cache(None)
def contract(r, v, bit):
    labels = coordinates(r)[0]
    return sum(1 << labels.index(labels[i] ^ bit) for i in positions(v) if labels[i] & bit)


@lru_cache(None)
def tests(r):
    result = []
    for normal in range(1, 1 << r):
        half = tuple(i for i in range(1 << r) if (i & normal).bit_count() % 2 == 0)
        # Deleting the pivot bit is an affine parametrization of both halves.
        other = tuple(i ^ (normal & -normal) for i in half)
        result.append((half, other))
    return result


def restrict(S, sites):
    return sum(((S >> x) & 1) << i for i, x in enumerate(sites))


@lru_cache(None)
def depth(r, S):
    if S == 0 or S.bit_count() == 1 << r:
        return 0
    best = r
    for half, other in tests(r):
        a = depth(r-1, restrict(S, half))
        if a+1 >= best:
            continue
        b = depth(r-1, restrict(S, other))
        best = min(best, 1+max(a, b))
    return best


@lru_cache(None)
def G(n, l, j):
    if j < 0 or j > n-min(n, l):
        return Q(0)
    p = Q(1)
    for s in range(n-min(n, l)+1, n+1):
        p *= min(Q(1), Q(2*(s-j), s))
    return p


@lru_cache(None)
def coefficients(n, l, j):
    weights, gains = [], []
    for i in range(l):
        s, h = n-i, l-i-1
        r = s-1
        overlap = G(r, 2*h, j)
        weights.append(Q(comb(r, j), 2 << r) * overlap)
        gains.append(G(n, i, j) * Q(max(2*j-s, 0), s) * overlap)
    x = Q(sum(comb(n-l, h) for h in range(j+1)), 1 << (n-l))
    return (x, sum(weights), max(weights, default=Q(0)),
            G(n, l, j), sum(gains), max(gains, default=Q(0)))


@lru_cache(None)
def thresholds(n, l, j, size):
    m = Q(size, 1 << n)
    x, C, max_w, P, K, max_v = coefficients(n, l, j)
    upper = (m*x-m*m*C+m*(1-m)*max_w)*(1 << n)
    lower = (m*P+max(0, m*m*K-m*(1-m)*max_v))*comb(n, j)
    return upper.__floor__(), lower.__ceil__()


def check_tree(n, l, S, increments):
    rho = 0
    for j, t in enumerate(increments):
        rho += t
        upper, lower = thresholds(n, l, j, S.bit_count())
        assert rho <= upper and t >= lower, (n, l, S, j, rho, upper, t, lower)


def exhaustive():
    pairs = 0
    trees = 0
    for r in range(4):
        n, N = r+1, 1 << r
        subsets = range(1 << N)
        Z = [tuple(span(row) for row in tops(r, A)) for A in subsets]
        for A in subsets:
            assert all(Z[translate(A, a)] == Z[A] for a in range(N))
        dims = [[len(W).bit_length()-1 for W in ZA] for ZA in Z]
        depths = [depth(r, A) for A in subsets]
        for A in subsets:
            for B in subsets:
                pairs += 1
                P = A | (B << N)
                T = inc(n, P)
                h = min(r, depths[A]+depths[B])
                best = max((A & translate(B, a)).bit_count() for a in range(N))
                assert N*best >= A.bit_count()*B.bit_count()
                last, prev = 0, None
                for j, (U, V) in enumerate(zip(Z[A], Z[B])):
                    W = U & V
                    o = len(W).bit_length()-1
                    if j:
                        assert j*o <= (n-j)*last
                        assert all(contract(r, v, 1 << i) in prev
                                   for v in W for i in range(r))
                    assert N*o >= best*comb(r, j)*G(r, h, j)
                    total = dims[A][j]+dims[B][j]
                    assert T[j] == total-o+last
                    if 2*j >= n:
                        assert (n-j)*(T[j]-total) >= (2*j-n)*o
                    else:
                        assert 2*(n-j)*T[j] >= n*total
                    last, prev = o, W
                assert T[n] == last
                for l in range(depth(n, P), n+1):
                    check_tree(n, l, P, T)
                    trees += 1
        print(f'All fixed-coordinate gluings on {n} bits passed.')
    print(f'{pairs} ordered child pairs and {trees} admissible set-depth pairs passed.')


def random_node(r, l, rng):
    if not l or rng.randrange(7) == 0:
        return ((1 << (1 << r))-1)*rng.randrange(2)
    normal = rng.randrange(1, 1 << r)
    pivot = normal & -normal
    S = 0
    for side in range(2):
        A = random_node(r-1, l-1, rng)
        for i in positions(A):
            x = (i & (pivot-1)) | ((i & -pivot) << 1)
            if (x & normal).bit_count() % 2 != side:
                x |= pivot
            S |= 1 << x
    return S


def larger():
    rng = Random(702195)
    count = strict = 0
    for n in range(5, 11):
        for l in range(1, min(n, 5)+1):
            for _ in range(10):
                S = random_node(n, l, rng)
                T = inc(n, S)
                check_tree(n, l, S, T)
                count += 1
                if 0 < S.bit_count() < (1 << n):
                    for j in range((n//2)+1, n-l+1):
                        base = Q(S.bit_count(), 1 << n)*comb(n, j)*G(n, l, j)
                        strict += thresholds(n, l, j, S.bit_count())[1] > base.__ceil__()
    assert strict > 0
    print(f'{count} larger affine trees passed, including {strict} strict rounded gains.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Keep assertions enabled.')
    exhaustive()
    larger()
