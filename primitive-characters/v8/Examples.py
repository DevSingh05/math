"""Finite independent checks associated with the examples in the field construction."""

from fractions import Fraction as R
from math import gcd, prod


def prime(q):
    return q >= 2 and all(q % r for r in range(2, q) if r * r <= q)


def prefactor(q, k):
    return R(q - 1, q + 1) + R(2, (q + 1) * q ** (2 * k))


def e(r):
    assert prime(r) and r != 7
    return r * (432 * r + 1)


assert gcd(e(5), e(11)) == 1
print("Coprime absolute curve discriminants", e(5), e(11))
# An example progression of odd primes congruent to 1 modulo 8, 9, 25 and 49,
# and -1 modulo every prime in [11,73]. The inequalities suffice at all primes >100.
first = [(2, 3), (3, 2), (5, 2), (7, 2)]
second = [p for p in range(11, 74) if prime(p)]
M = prod(q**a for q, a in first)
N = prod(second)
assert gcd(M, N) == 1 and M == 88200
x = 1 + M * ((-2 * pow(M, -1, N)) % N)
assert (x - 1) % M == 0 and (x + 1) % N == 0 and gcd(x, M * N) == 1
f1 = prod(prefactor(q, k) for q, k in first)
f2 = R(1, 2) * prod(prefactor(q, 1) for q in second)
print("Progression", x, "mod", M * N)
print("Bound for B on this progression above 100", (f1 + f2) / 2 + R(1, 10000))
assert (f1 + f2) / 2 + R(1, 10000) < R(1, 8)
for p in range(24, 1800):
    if not prime(p):
        continue
    ranks = [m for m in (3, 4, 5, 7) if (p + 1) % m == 0] + [8]
    m = min(ranks)
    assert m in {3, 4, 5, 7, 8} and p - 1 > 2
    if m == 8:
        assert p % 4 == 1
        u = next(a for a in range(2, p) if a * a % p == p - 1)
        A = (u, 0, 0, -u % p)
        B = (0, 1, p - 1, 0)
        eye = (1, 0, 0, 1)

        def neg(V):
            return tuple(-t % p for t in V)

        def mul(X, Y):
            return tuple(
                sum(X[2 * i + k] * Y[2 * k + j] for k in (0, 1)) % p
                for i in (0, 1)
                for j in (0, 1)
            )

        assert mul(A, A) == mul(B, B) == neg(eye)
        assert mul(A, B) == neg(mul(B, A))
        G = {eye, A, B, mul(A, B)}
        H = G | {neg(x) for x in G}
        assert len(H) == 8 and {mul(g, h) for g in H for h in H} == H
        # A moves both eigenspaces of B because A and B anticommute.
    q = p
    c = R(2, q * (q * q - 1))
    h = R(2, q)
    I = c * c + h * h + ((1 - c - h) ** 2 + q * q * c * c) / 2
    assert I < R(1, 2)
print(
    "Exact order-eight matrices and trace collision check through the indicated range passed"
)
