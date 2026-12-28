"""Finite test at growth 1 + sqrt(17) and 1 + sqrt(33) for primitive three-letter substitutions.
This script uses only the Python standard library. Run with assertions enabled.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product
from math import comb, gcd, prod

MAX_ROW = 7
DEGREE = 6
PERM = list(permutations(range(3)))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def cross(x, y):
    a, b, c = x
    d, e, f = y
    return b*f-c*e, c*d-a*f, a*e-b*d


def primitive(x):
    g = gcd(*x)
    assert g > 0
    if next(u for u in x if u) < 0:
        g = -g
    return tuple(a//g for a in x)


def kernel(M):
    for a, b in permutations(M, 2):
        c = cross(a, b)
        if any(c):
            v = primitive(c)
            assert not any(multiply(M, v))
            return v
    raise AssertionError("matrix of rank below two")


def multiply(M, x):
    return tuple(dot(row, x) for row in M)


def matrices(norm):
    rows = [r for r in product(range(MAX_ROW+1), repeat=3)
            if 1 <= sum(r) <= MAX_ROW]
    for M in product(rows, repeat=3):
        (a,b,c), (d,e,f), (g,h,i) = M
        if a+e+i != 2 or a*e+a*i+e*i-b*d-c*g-f*h != -norm:
            continue
        if dot(M[0], cross(M[1], M[2])) != 0:
            continue
        # Positive trace gives a loop. Every ordered pair must be
        # connected by a path of one or two edges.
        if any(not (M[u][v] or (M[u][w] and M[w][v])) for u,v,w in PERM):
            continue
        if any(tuple(tuple(M[u][v] for v in p) for u in p) < M for p in PERM):
            continue
        yield M


@lru_cache(None)
def words(row):
    letters = tuple(i for i, a in enumerate(row) for _ in range(a))
    return sorted(set(permutations(letters)))



@lru_cache(None)
def signed_row(w, K):
    r = [0,0,0]
    sign = 1
    for j in w:
        r[j] += sign
        if K[j] % 2:
            sign = -sign
    return tuple(r)


def in_image(T, K):
    cols = list(zip(*T))
    normal = next((cross(a,b) for a,b in permutations(cols,2) if any(cross(a,b))), None)
    if normal:
        assert not any(multiply(cols, normal))
        return dot(normal, K) == 0
    return any(any(c) and not any(cross(K,c)) for c in cols)


def v2(a):
    assert a
    return (abs(a)&-abs(a)).bit_length()-1


def root(M):
    # B_j = 4 (M/2)^j 1 is integral for j>=1 by its recurrence.
    # The component on the nonunit eigenline of M/2 in B_128 is
    # zero modulo 2^254. Keep the remaining column as integers.
    a=(1,1,1)
    for i in range(128):
        a=multiply(M,a)
    r=v2(gcd(*a))-128+2
    assert 0<=r<=20
    return tuple(y // 2**(r+126) for y in a)

@lru_cache(None)
def binomial(a, k):
    return comb(a,k) if a >= 0 else (-1)**k * comb(k-a-1,k)


def obstruction(M, w, K, z):
    # Work modulo t^(DEGREE+1), with X = 1+t.
    cols = [z]
    for _ in range(DEGREE+1):
        cols.append(multiply(M, cols[-1]))
    Q = [[binomial(a,k+1) for k in range(DEGREE+1)] for a in cols[-1]]
    row = [list(t) for t in zip(*(cross(v,K) for v in zip(*Q)))]
    for v in reversed(cols[:-1]):
        out = [[0]*(DEGREE+1) for _ in range(3)]
        for i in range(3):
            a = 0
            for j in w[i]:
                for k in range(DEGREE+1):
                    out[j][k] += sum(row[i][l]*binomial(a,k-l) for l in range(k+1))
                a += v[j]
        row = out
    pivot = min((r for r in row if r[0]), key=lambda r: abs(r[0]) & -abs(r[0]))
    assert v2(pivot[0]) == 29
    for r in row:
        quot = []
        for k in range(DEGREE+1):
            q = Fraction(r[k]-sum(pivot[k-j]*quot[j] for j in range(k)),pivot[0])
            if q.denominator % 2 == 0:
                return k
            quot.append(q)
    return None



def main(norm):
    counts = Counter()
    for M in matrices(norm):
        counts["matrices"] += 1
        K = kernel(M)
        z = root(M)
        lists = [words(r) for r in M]
        counts["orders"] += prod(map(len,lists))
        if any((x-y)%2 for x,y in zip(z,K)):
            continue
        counts["parity_matrices"] += 1
        counts["parity_orders"] += prod(map(len,lists))
        if norm == 16:
            assert v2(gcd(*cross(z,K))) == 1
        for w in product(*lists):
            if not in_image([signed_row(a,K) for a in w], K):
                continue
            counts["image_orders"] += 1
            assert norm == 16
            k = obstruction(M,w,K,z)
            if k is None:
                raise AssertionError(("unresolved", M,w))
            counts["degree_" + str(k)] += 1
    print("Trace 2, product", -norm, "maximum image length",MAX_ROW)
    for name in sorted(counts):
        print(name,counts[name])
    print("Unresolved orderings 0")


if __name__ == "__main__":
    assert __debug__
    main(16)
    main(32)
