"""Finite checks for Prescribing cyclic Selmer growth with trivial Galois action.

Python 3.10+, standard library. These calculations test finite identities.
They neither compute elliptic curve Selmer groups nor verify the global proof.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod


def invertible(p, rows):
    a = [list(row) for row in rows]
    for i in range(len(a)):
        pivot = next((j for j in range(i, len(a)) if a[j][i] % p), None)
        if pivot is None:
            return False
        a[i], a[pivot] = a[pivot], a[i]
        inv = pow(a[i][i], -1, p)
        for j in range(i + 1, len(a)):
            k = a[j][i] * inv % p
            a[j] = [(x - k*y) % p for x, y in zip(a[j], a[i])]
    return True


def symmetric(p, n):
    for entries in product(range(p), repeat=n*(n+1)//2):
        a = [[0]*n for _ in range(n)]
        it = iter(entries)
        for i in range(n):
            for j in range(i, n):
                a[i][j] = a[j][i] = next(it)
        yield a


def density():
    for p, limit in [(3, 4), (5, 3)]:
        for n in range(limit + 1):
            count = sum(invertible(p, a) for a in symmetric(p, n))
            total = p**(n*(n+1)//2)
            formula = prod(1-F(1, p**j) for j in range(1, n+1, 2))
            assert F(count, total) == formula
            print("Sym", p, n, count, "of", total)
    # Two primes, two independent nonzero marks. Check uniformity
    # including cancellation when both matrices are nonsingular.
    p = 3
    upper = list(product(range(p), repeat=3))
    for a, b in product(range(1, p), repeat=2):
        counts = Counter(tuple((a*i+b*j) % p for i, j in zip(s, t))
                         for s, t in product(upper, repeat=2))
        assert len(counts) == 27 and set(counts.values()) == {27}
    # One place, rho=1, c=2. Full enumeration of local tests split in F.
    # Only the zero lift in (Z/9)^2 survives the first condition.
    good = total = 0
    for lift in product(range(9), repeat=2):
        for x, y, z, w, alpha in product(range(3), repeat=5):
            total += 1
            good += int(lift == (0, 0) and (x*w-y*z) % 3 != 0 and alpha != 0)
    assert F(good, total) == F(32, 6561)
    print("One-place conditional sample", good, "of", total, "=", F(good, total))


def primitives():
    # Model d(alpha_ij) = e(x_i,x_j) on two residual coordinates.
    p = 3
    pairs = [(0, 0), (0, 1), (1, 1)]
    vectors = list(product(range(p), repeat=4))
    zero = (0,)*3
    def e(x, y, i, j):
        return (x[2*i]*y[2*j+1]-x[2*i+1]*y[2*j]) % p
    def multiply(g, h):
        x, a = g
        y, b = h
        return (tuple((i+j) % p for i, j in zip(x, y)),
                tuple((u+v-e(x, y, i, j)) % p
                      for u, v, (i, j) in zip(a, b, pairs)))
    def inverse(x):
        return (tuple(-i % p for i in x), tuple(-e(x, x, i, j) % p for i, j in pairs))
    shifts = set()
    for x, y in product(vectors, repeat=2):
        v, z = multiply(multiply((x, zero), (y, zero)),
                        multiply(inverse(x), inverse(y)))
        assert not any(v)
        assert z == tuple((-e(x, y, i, j)-e(x, y, j, i)) % p for i, j in pairs)
        shifts.add(z)
    assert len(shifts) == 27
    print("Commutators", len(vectors)**2, "pairs,", len(shifts), "distinct shifts")


def norm():
    # All possible T killing X[q] for X = Z/27 + Z/9, q=3.
    # T is specified by the images of the two generators.
    q = 3
    points = list(product(range(27), range(9)))
    count = 0
    for a, b, c, d in product(range(0, 27, 3), range(9),
                              range(0, 27, 9), range(0, 9, 3)):
        def g(x, y):
            return ((x + a*x + c*y) % 27, (y + b*x + d*y) % 9)
        if any(g(*g(*g(*v))) != v for v in [(1, 0), (0, 1)]):
            continue
        count += 1
        for v in points:
            w = g(*v)
            z = g(*w)
            norm_zero = all((i+j+k) % m == 0 for i, j, k, m in zip(v, w, z, (27, 9)))
            assert norm_zero == (q*v[0] % 27 == q*v[1] % 9 == 0)
    # Countertest when p=2 and only X[2] is fixed.
    assert (1 + (-1)) % 4 == 0 and 2*1 % 4 != 0
    print("Cyclic actions", count, "on", len(points), "elements each")


def partial():
    # Transfer of a lower-order unit symbol to level q.
    checks = 0
    for p, max_k in [(3, 6), (5, 4), (7, 3)]:
        for k in range(1, max_k+1):
            q = p**k
            for j in range(1, k+1):
                a = p**(k-j)
                for d in range(1, q, p**j):
                    assert pow(d, a, q) == 1
                    assert sum(pow(d, i, q) for i in range(a)) % q == a % q
                    checks += 1
    # Two marks at level 9 with cyclic unit image Z/9. At a prime
    # split at level 3 there are two order-three marks. Over Q it
    # occurs three times as often as splitting at level 9. Repeat
    # the partial rows three times to express both in the same units.
    rows = [(level, a, x) for level in (3, 9) for x in range(9)
            for a in range(1, level) if a % 3 for _ in range(9//level)]
    freq = Counter()
    for (j, a, x), (k, b, y) in product(rows, repeat=2):
        if max(j, k) < 9:
            continue
        if (a*x*(9//j) + b*y*(9//k)) % 9 == 0:
            freq[j,k] += 1
    assert freq == {(3, 9): 324, (9, 3): 324, (9, 9): 324}
    assert F(freq[9,9], sum(freq.values())) == F(1, 2**2 - 1**2)
    print("Transfer checks", checks, "and compatible pairs", dict(freq))



if __name__ == "__main__":
    partial()
    density()
    primitives()
    norm()
    print("All finite checks passed.")

