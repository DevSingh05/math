"""Finite checks for the complementary-rates argument in Section 15."""

from itertools import product
from math import erfc, log2, sqrt
from random import Random


def span(rows):
    result = {0}
    for row in rows:
        result |= {row ^ value for value in result}
    return result


def rank(rows):
    basis = {}
    for row in rows:
        while row:
            lead = row.bit_length()
            if lead not in basis:
                basis[lead] = row
                break
            row ^= basis[lead]
    return len(basis)


def polynomial_basis(m, degree):
    return [sum(1 << i for i in range(2**m) if i & j == j)
            for j in range(2**m) if j.bit_count() <= degree]


def check_duality(m, d):
    n = 2**m
    basis = polynomial_basis(m, d)
    lower = polynomial_basis(m, m - d - 1)
    ambient = basis + [word << n for word in basis]
    lowpair = lower + [word << n for word in lower]
    kernel_constraints = [sum(((x >> i) & 1) << j for j, x in enumerate(ambient))
                          for i in range(2*n)]
    lower_constraints = [sum(((x >> i) & 1) << j for j, x in enumerate(lowpair))
                         for i in range(2*n)]
    count = 0
    for forms in product(range(4), repeat=n):
        support = sum(bool(f) for f in forms)
        upper_rows, lower_rows = [], []
        for i, f in enumerate(forms):
            if f:
                for rows, matrix in ((upper_rows, kernel_constraints),
                                     (lower_rows, lower_constraints)):
                    rows.append((matrix[i] if f & 1 else 0)
                                ^ (matrix[i+n] if f & 2 else 0))
            else:
                lower_rows.extend((lower_constraints[i], lower_constraints[i+n]))
        assert len(lowpair) - rank(lower_rows) == support - rank(upper_rows)
        count += 1
    return count


def check_character():
    rng = Random(417)
    count = 0
    for n in range(1, 6):
        mask = 2**n - 1
        for _ in range(200):
            rows = [rng.randrange(1 << (2*n)) for _ in range(rng.randrange(2*n+1))]
            offset = rng.randrange(1 << (2*n))
            code = span(rows)
            for sites in range(1 << n):
                selected = sites | (sites << n)
                r = rank(row & selected for row in rows)
                signs = sum((-1) ** ((x & (x >> n) & sites & mask).bit_count())
                            for x in (word ^ offset for word in code))
                assert (abs(signs) << sites.bit_count()) <= (
                    len(code) << (2*sites.bit_count() - r))
                count += 1
    return count


def constants():
    rate = erfc(4 / sqrt(2)) / 2
    left, right = .2, .25
    for _ in range(60):
        p = (left + right)/2
        h = -p*log2(p) - (1-p)*log2((1-p)/3)
        if h < 2*(1-rate):
            left = p
        else:
            right = p
    lam = (1-4*p)/3
    z, D = log2(1+lam), log2((1+lam)/(1-3*lam))
    assert abs(z - 2*rate - p*D) < 1e-12
    assert log2(1+3*lam)/2 < .5 < 1-z
    print("p, 31p/32, v, 1-z", p, 31*p/32, log2(1+3*lam)/2, 1-z)


if __name__ == "__main__":
    constants()
    print("Supported kernel identities", sum(check_duality(m, d)
          for m, d in ((1, 0), (2, 1), (3, 1), (3, 2))))
    print("Affine character comparisons", check_character())
