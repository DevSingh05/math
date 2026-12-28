"""Check signed principal values by direct finite-field sums.

Run with Python 3.10+ and SymPy (tested with Python 3.12.16, SymPy 1.14.0).
    python3 JacobiPrincipal161.py

No input files or network required. At each level d the ray generator
rho = 1 + d^2 zeta_d has squarefree norm. Its reduction determines the
residue of zeta_d at the unique prime dividing rho above each norm factor.
We evaluate the signed sums there and multiply in Z[X]/(Phi_d).
No computations in this file are needed as hypotheses of the proof.
"""
from collections import Counter
from itertools import product
from math import gcd

import sympy as sp

X = sp.Symbol("X")
LEVELS = (3, 4, 5, 6, 8, 10)


def residue_table(d, p):
    """Return e(x) such that chi(x) = zeta_d^e(x), with entry 0 unused."""
    if (p - 1) % d:
        raise ArithmeticError(f"Unexpected residue degree at d={d}, p={p}")
    z = -pow(d * d, -1, p) % p
    index = {pow(z, i, p): i for i in range(d)}
    if len(index) != d or pow(z, d, p) != 1:
        raise ArithmeticError(f"Wrong root order at d={d}, p={p}")
    return [None] + [index[pow(x, (p - 1) // d, p)] for x in range(1, p)]


def direct_sum(d, label, table):
    """Count nonzero tuples of sum 1, sorted by their product character."""
    p = len(table)
    if len(label) == 2:
        a, b = label
        counts = Counter((a * table[t] + b * table[(1 - t) % p]) % d
                         for t in range(2, p))
    else:
        a, b, c = label
        counts = Counter((a * table[t] + b * table[u] +
                          c * table[(1 - t - u) % p]) % d
                         for t in range(1, p) for u in range(1, p)
                         if (1 - t - u) % p)
    return (-1) ** (len(label) - 1) * sum(n * X**j for j, n in counts.items())


def predicted_value(d, label, phi):
    """Compute rho^Theta from the fractional parts and inverse automorphisms."""
    value = 1
    for u in range(1, d):
        if gcd(u, d) != 1:
            continue
        numerator = sum((-u * a) % d for a in label) - ((-u * sum(label)) % d)
        exponent, remainder = divmod(numerator, d)
        if remainder or exponent < 0:
            raise ArithmeticError("Exponent outside the expected range")
        conjugate = 1 + d**2 * X**pow(u, -1, d)
        value = sp.rem(value * conjugate**exponent, phi, X)
    return value


def check_level(d):
    phi = sp.cyclotomic_poly(d, X)
    rho = 1 + d**2 * X
    norm = sp.resultant(phi, rho, X)
    factors = sp.factorint(norm)
    if any(e != 1 for e in factors.values()):
        raise ArithmeticError(f"Norm is not squarefree at d={d}")
    primes = sorted(map(int, factors))
    tables = [residue_table(d, p) for p in primes]
    signs = [1 if h[-1] == 0 else -1 for h in tables]
    labels = list(product(range(1, d), repeat=2))
    if d in (3, 4, 6, 8):
        labels += [(1, d - 1, 1), (1, 1, 1)]
    counts = Counter()
    for label in labels:
        if sum(label) % d == 0:
            continue
        lhs = 1
        for h in tables:
            lhs = sp.rem(lhs * direct_sum(d, label, h), phi, X)
        rhs = predicted_value(d, label, phi)
        if lhs != rhs:
            raise ArithmeticError(f"d={d}, label={label}, direct={lhs}, predicted={rhs}")
        counts[len(label)] += 1
    print(f"d={d:2d}  norm={norm}  primes={primes}  chi(-1)={signs}  "
          f"binary={counts[2]}  ternary={counts[3]}  PASS")
    return counts


if __name__ == "__main__":
    total = Counter()
    for level in LEVELS:
        total.update(check_level(level))
    if total != Counter({2: 154, 3: 7}):
        raise ArithmeticError(f"Unexpected coverage {total}")
    print(f"PASS  {sum(total.values())} exact identities, "
          f"{total[2]} binary and {total[3]} ternary")
