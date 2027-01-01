"""Exact arithmetic checks on constants and the cancellation example."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import prod


def determinant(a):
    n = len(a)
    return sum((-1) ** sum(p[i] > p[j] for i, j in combinations(range(n), 2))
               * prod(row[k] for row, k in zip(a, p)) for p in permutations(range(n)))


def endpoint_checks():
    h = Q(1, 64)
    assert 16**3 * h**2 == 1
    rho = Q(3, 2)
    work = 16 * 5
    assert 8 * rho**2 + 2 * rho == 21 < 5**2
    assert 2 + work * h == Q(13, 4) < 4
    inner = Q(1, 32)
    assert 8 + 2 / inner == 72 < 9**2
    assert h + 2*h*h + 2*inner + 9*h == Q(449, 2048) < Q(1, 4)
    for d in (2, 3):
        # Covariance of (q_j - q_i, q_k - q_i) directly from incidence rows.
        rows = [[int(k == a*d + j) - int(k == j) for k in range(3*d)]
                for a in (1, 2) for j in range(d)]
        gram = [[sum(x*y for x, y in zip(v, w)) for w in rows] for v in rows]
        assert determinant(gram) == 3**d
        assert Q(2, 3)*2*d == Q(4*d, 3)


def cancellation():
    # Each pair gives the constant and the coefficient of the unknown real.
    def coefficients(u):
        return u*u, u-u*u
    early, late = coefficients(Q(2, 3)), coefficients(Q(1, 3))
    assert early == (Q(4, 9), Q(2, 9))
    assert late == (Q(1, 9), Q(2, 9))
    assert tuple(a-b for a, b in zip(early, late)) == (Q(1, 3), 0)
    assert coefficients(0)[1] == coefficients(1)[1] == 0
    assert coefficients(Q(1, 2))[1] == Q(1, 4)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization.")
    endpoint_checks()
    cancellation()
    print("Matching constants, two covariance determinants and cancellation checked.")
