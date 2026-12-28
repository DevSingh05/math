"""Exact exceptional-line and truncated-series checks for growth 2+2 sqrt(2).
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


def matrices():
    rows = [r for r in product(range(MAX_ROW+1), repeat=3)
            if 1 <= sum(r) <= MAX_ROW]
    for M in product(rows, repeat=3):
        (a,b,c), (d,e,f), (g,h,i) = M
        if a+e+i != 4 or a*e+a*i+e*i-b*d-c*g-f*h != -4:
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


@lru_cache(None)
def prefixes(w):
    result, e = [], [0,0,0]
    for j in w:
        result.append((j,tuple(e)))
        e[j] += 1
    return result


def candidates(M, w, normal, K):
    # An exponent e restricted to the image plane is indexed by normal x e.
    coeff = Counter()
    for (a,e), (b,f), (c,g) in product(*(prefixes(s) for s in w)):
        if a == b or b == c or a == c:
            continue
        power = tuple(map(sum, zip(e,f,g)))
        coeff[cross(normal,power)] += (b-a)*(c-b)*(c-a)//2
    coeff = {t:k for t,k in coeff.items() if k}
    if not coeff:
        return
    ref = min(coeff)
    lines = {primitive(tuple(a-b for a,b in zip(e,ref))) for e in coeff if e != ref}
    for z in sorted(lines):
        if any((a-b)%2 for a,b in zip(z,K)):
            continue
        if any((a-2*b)%4 for a,b in zip(multiply(M,z),K)):
            continue
        # Two restricted exponents agree on z iff their indices
        # differ by a multiple of z.
        sums = Counter()
        for key,value in coeff.items():
            sums[cross(key,z)] += value
        if not any(sums.values()):
            yield z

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
    for r in row:
        quot = []
        for k in range(DEGREE+1):
            q = Fraction(r[k]-sum(pivot[k-j]*quot[j] for j in range(k)),pivot[0])
            if q.denominator % 2 == 0:
                return k
            quot.append(q)
    return None


def exclude(M, w, K, z):
    for _ in range(4):
        if gcd(*cross(z,K)) == 2:
            k = obstruction(M,w,K,z)
            if k is not None:
                return k
        col = multiply(M,z)
        assert all(a%2 == 0 for a in col)
        z = tuple(a//2 for a in col)
        assert gcd(*z) == 1
    raise AssertionError(("unresolved", M,w,K,z))


def main():
    totals = Counter()
    drops = Counter()
    for M in matrices():
        limit = max(map(sum,M))
        totals[limit,"matrices"] += 1
        normal, K = kernel(list(zip(*M))), kernel(M)
        lists = [words(row) for row in M]
        totals[limit,"orders"] += prod(map(len,lists))
        if dot(normal,K)%2:
            continue
        for w in product(*lists):
            if not in_image([signed_row(s,K) for s in w],K):
                continue
            for z in candidates(M,w,normal,K):
                totals[limit,"lines"] += 1
                drops[limit,exclude(M,w,K,z)] += 1
    for limit in range(1,MAX_ROW+1):
        if totals[limit,"matrices"]:
            print("Maximum size",limit, "matrices",totals[limit,"matrices"],
                  "orders",totals[limit,"orders"],"lines",totals[limit,"lines"],
                  "drops", [drops[limit,j] for j in range(DEGREE+1)])
    print("Unresolved pairs 0")


if __name__ == "__main__":
    assert __debug__
    main()
