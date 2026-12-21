"""Clean-row elimination for three versus four weights. Needs Python 3 and SymPy."""

from sympy.polys.rings import ring
from sympy import ZZ
from itertools import product
from functools import lru_cache


R, u, x = ring("u,x", ZZ)
one, zero = R.one, R.zero


@lru_cache(None)
def valid(F):
    if not F:
        return True
    return any(P.degree() >= 3 and abs(P.LC) == 1 for P, _ in F.factor_list()[1])


def eliminate(eq):
    m = None
    for i, f in enumerate(eq):
        if not f:
            continue
        if f.degree(u) == 0:
            m = f.drop(u) if m is None else m.gcd(f.drop(u))
            if m.degree() < 3:
                return False
        else:
            for g in eq[:i]:
                if g.degree(u) <= 0:
                    continue
                # The first variable in R is u. The common-zero condition
                # implies that this univariate resultant vanishes at x=a.
                h = f.resultant(g)
                if not h:
                    continue
                m = h if m is None else m.gcd(h)
                if m.degree() < 3:
                    return False
    if m is not None and not valid(m):
        return False
    return m if m is not None else True


def explore(stop=11, visit=None):
    def rec(A, B, V, W, seq, eq):
        n = len(A)
        if visit is not None:
            visit(seq, stop)
        if n == stop + 1:
            yield seq, eq, V, W, eliminate(eq)
            return
        residual = one - sum(A[i] * B[n - i] for i in range(1, n))
        # No simultaneous a,b. Introduce new weights in order of appearance.
        # The first die uses 0,a,u, and the second 0,b,v,w (0 means absence).
        for i, j in product(range(3), range(3 if W[2] is None else 4)):
            if i == j == 1:
                continue
            # A single fractional product cannot supply a full sum.
            if i == j == 0 and n <= 3:
                continue
            if i == j == 0 and sum(bool(A[k] and B[n - k]) for k in range(1, n)) < 2:
                continue
            v, w = V[:], W[:]
            if v[i] is None and w[j] is None:
                v[i] = u
                w[j] = residual - u
                e = eq
            elif v[i] is None:
                v[i] = residual - w[j]
                e = eq
            elif w[j] is None:
                w[j] = residual - v[i]
                e = eq
            else:
                e = eq + [residual - v[i] - w[j]]
                if eliminate(e) is False:
                    continue
            if not v[i] and i or not w[j] and j:
                continue
            if i == 2 and v[i] in (x, one):
                continue
            if j >= 2 and w[j] in (one, one - x):
                continue
            if j == 3 and w[2] == w[3]:
                continue
            yield from rec(A + [v[i]], B + [w[j]], v, w, seq + [(i, j)], e)

    yield from rec(
        [one, x], [one, one - x], [zero, x, None], [zero, one - x, None, None], [], []
    )


def grid():
    counts = [0] * 11

    def visit(seq, stop):
        n = len(seq) + 1
        counts[n - 1] += 1
        if n < stop:
            # Before using row n+1, an interior product must be positive.
            I, J = zip(*([(1, 1)] + seq))
            assert any(i and j for i, j in zip(I, reversed(J)))

    assert not list(explore(visit=visit))
    assert counts == [1, 5, 30, 213, 1156, 130, 19, 9, 2, 2, 0]
    return counts[1:]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    print("Clean-row candidates through equations 2 to 11:", grid())
