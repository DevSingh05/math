"""Enumerate every primitive nonnegative integer matrix of size three
with eigenvalues 4, mu, 0 where mu is 2 or -2, using a sorted positive
primitive right Perron vector. Equal coordinates do not break ties.

Let p, q be primitive positive integer right and left Perron vectors.
The adjugate of 4I-M equals h p q^T for a positive integer h, since
each column is an integer multiple of p and each row of multiples is
an integer multiple of q. Its trace is 4(4-mu), by differentiating
the characteristic polynomial at 4. Thus sum(p) <= 24.

Conversely Mp=4p, tr(M)=4+mu and tr(M^2)=20 force the other eigenvalues
to have sum mu and product zero. The matrix M^2-mu M is strictly positive
for primitive M since it is 4(4-mu) times the Perron projection. Testing
this positivity suffices because it gives a path between every pair and
the trace guarantees a loop. Count orderings with labels kept distinct.
Supply a text file as the sole argument for an independent list comparison.
"""
from itertools import combinations_with_replacement, product
from math import comb, gcd, prod
import sys


def rows(p, target):
    a, b, c = p
    for x in range(target // a + 1):
        for y in range((target - a*x) // b + 1):
            z, r = divmod(target - a*x - b*y, c)
            if not r:
                yield x, y, z


def apply(m, x):
    return tuple(sum(a*b for a, b in zip(row, x)) for row in m)


def enumerate_matrices():
    for p in combinations_with_replacement(range(1, 23), 3):
        if sum(p) > 24 or gcd(*p) != 1:
            continue
        for m in product(*(rows(p, 4*t) for t in p)):
            mu = sum(m[i][i] for i in range(3)) - 4
            if abs(mu) != 2:
                continue
            cols = [apply(m, col) for col in zip(*m)]
            if sum(cols[i][i] for i in range(3)) != 20:
                continue
            if all(cols[j][i] > mu*m[i][j] for i in range(3) for j in range(3)):
                n = prod(comb(a+b+c, a)*comb(b+c, b) for a,b,c in m)
                yield m, (n, p, mu)


def read_cases(path):
    listed = {}
    with open(path) as inp:
        for line in inp:
            t = tuple(map(int, line.split()))
            assert len(t) == 20
            n, p, m = t[0], t[1:4], (t[4:7], t[7:10], t[10:13])
            mu, w, v = t[13], t[14:17], t[17:]
            assert m not in listed
            for x, eigenvalue in ((p,4), (w,mu), (v,0)):
                assert gcd(*x) == 1 and apply(m, x) == tuple(eigenvalue*a for a in x)
            listed[m] = (n, p, mu)
    return listed


if __name__ == "__main__":
    assert __debug__ and len(sys.argv) <= 2
    records = list(enumerate_matrices())
    found = dict(records)
    assert len(records) == len(found)
    for u in (-2, 2, None):
        sizes = [n for n, p, mu in found.values() if u is None or mu == u]
        print("mu", u if u else "both", "matrices", len(sizes), "orderings", sum(sizes))
    if len(sys.argv) == 2:
        listed = read_cases(sys.argv[1])
        assert found == listed
        print("Exact list match. Counts and integer eigenvectors checked.")
