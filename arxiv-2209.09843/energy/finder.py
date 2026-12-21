"""Optional discovery code for integer crossing certificates.

Uses NumPy and SciPy/HiGHS to propose combinations only. A successful result
is checked by integer operations in verify.py before it can be returned.
Failure to find a certificate has no mathematical significance.
"""

import warnings
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import gcd, lcm

import numpy as np
from scipy.optimize import linprog

from verify import verify


def lp(*args, **kwargs):
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", message="Unrecognized options detected")
        return linprog(*args, **kwargs, options={"threads": 1})


def exact_solution(C, target, terms, y):
    """Solve for positive coefficients using the tight constraints."""
    support = np.flatnonzero(y > 1.0e-9)
    if not len(support):
        return
    active = np.argsort(abs(C @ y + target))
    n = len(support)
    eq = {}
    for i in active:
        if abs(C[i] @ y + target[i]) > 1.0e-5:
            break
        row = [Fraction(int(v)) for v in C[i, support]] + [Fraction(-int(target[i]))]
        for k, old in eq.items():
            if row[k]:
                row = [a - row[k] * b for a, b in zip(row, old)]
        j = next((j for j, v in enumerate(row[:-1]) if v), None)
        if j is None:
            continue
        row = [a / row[j] for a in row]
        for k, old in eq.items():
            if old[j]:
                eq[k] = [a - old[j] * b for a, b in zip(old, row)]
        eq[j] = row
        if len(eq) == n:
            break
    if len(eq) != n or any(r[-1] <= 0 for r in eq.values()):
        return
    D = lcm(*(r[-1].denominator for r in eq.values()))
    sizes = [int(D * eq[j][-1]) for j in range(n)]
    common = gcd(*sizes)
    return [[v // common, [int(t) for t in terms[i]]] for i, v in zip(support, sizes)]


def choose_cuts(linear, M):
    n = len(linear)
    A = M[1:, 1:]
    _, U = np.linalg.eigh(A)
    proposals = []

    def consider(p):
        if p @ M @ p - p @ linear < -1.0e-7:
            proposals.append(p)

    for v in U.T[: min(n - 1, 5)]:
        for k in [1, 2, 3, 5, 10, 15, 25, 50, 100]:
            w = np.round(k * v / max(abs(v)))
            for h in (0, 1):
                consider(np.r_[h, w])
                consider(np.r_[h, -w])
    if not proposals and n <= 16:
        corners = np.array(list(product((0.0, 1.0), repeat=n - 1)))
        for h in (0, 1):
            b = linear[1:] - 2 * h * M[0, 1:]
            for center in (0.5 * np.linalg.pinv(A, rcond=1.0e-8) @ b, np.zeros(n - 1)):
                Z = np.floor(center) + corners
                if abs(Z).max() > 5000:
                    continue
                value = np.sum(Z * (Z @ A - b), axis=1)
                for i in np.argsort(value)[:12]:
                    if value[i] < -1.0e-7:
                        consider(np.r_[h, Z[i]])
    if not proposals:
        return
    return np.unique(np.array(proposals, dtype=np.int64), axis=0)


def find(n, rows, forced, limit=80, seed=0):
    """Solve for the given number of B classes, full sum rows, and required rows.

    Unit weights must come first on both dice. All entries in the rows are
    integers and the cells are in row-major order.
    """
    R = np.asarray(rows, dtype=np.int64)
    count, p = R.shape
    assert p % n == 0
    required = {tuple(r) for r in forced}
    target = np.array([int(tuple(r) in required) for r in rows])
    assert target.sum()
    pairs = list(combinations_with_replacement(range(p), 2))
    ij = np.array([(i, j) for i, j in pairs])
    a = ij[:, 0]
    b = ij[:, 1]
    cross = R[:, (a // n) * n + b % n] * R[:, (b // n) * n + a % n]

    def scores(t):
        return cross @ ((t[:, a] * t[:, b]) * (1 + (a != b))).T - R @ t.T

    terms = np.vstack(
        [
            np.array(
                [
                    np.r_[head, np.cos(np.arange(1, p) * x).round()]
                    for head in (0, 1)
                    for x in range(seed, seed + 50)
                ],
                dtype=np.int64,
            ),
            np.eye(p, dtype=np.int64),
            -np.eye(p, dtype=np.int64),
        ]
    )
    C = scores(terms)
    for _ in range(limit):
        dual = lp(
            -target,
            A_ub=-C.T,
            b_ub=np.zeros(len(terms)),
            A_eq=np.ones((1, count)),
            b_eq=[1.0],
        )
        if not dual.success or dual.fun > -1.0e-7:
            sol = lp(1 + np.sum(abs(terms), axis=1), A_ub=C, b_ub=-target)
            if not sol.success:
                return
            cert = exact_solution(C, target, terms, sol.x)
            if cert and verify(n, rows, cert, forced):
                return cert
            return
        v = dual.x @ cross
        matrix = np.zeros((p, p))
        matrix[a, b] = matrix[b, a] = v
        extra = choose_cuts(dual.x @ R, matrix)
        if extra is None:
            return
        terms = np.vstack([terms, extra])
        C = np.column_stack([C, scores(extra)])
