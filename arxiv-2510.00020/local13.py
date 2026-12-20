"""Exact sieve and local certificates for Thirteen.md. Requires Python 3 and SymPy.

gf uses descending coefficients. The small linear algebra routines below use
ascending coefficients, including all polynomials in param() and inside test().
"""

import itertools
from sympy.polys import galoistools as gf
from sympy.polys.domains import ZZ
from math import comb, gcd


def cases(p, a):
    f = [(-1) ** i * comb(13, i) % p for i in range(12, 0, -1)] + [(1 + a**13) % p]
    fs = gf.gf_factor(f, p, ZZ)[1]
    check = [1]
    for g, e in fs:
        assert gf.gf_irreducible_p(g, p, ZZ)
        for _ in range(e):
            check = gf.gf_mul(check, g, p, ZZ)
    assert check == gf.gf_monic(f, p, ZZ)[1]
    for powers in itertools.product(*(range(e + 1) for g, e in fs)):
        d = sum(e * (len(g) - 1) for e, (g, _) in zip(powers, fs))
        if d not in (2, 4, 6):
            continue
        h = [1]
        for e, (g, _) in zip(powers, fs):
            for _ in range(e):
                h = gf.gf_mul(h, g, p, ZZ)
        sh = gf.gf_compose(h, [p - 1, 1], p, ZZ)
        mirror = d == 6 and gf.gf_mul(h, sh, p, ZZ) == check
        if h == sh or mirror:
            yield h, mirror


def trim(u):
    while u and not u[-1]:
        u.pop()
    return u


def rem(u, g, p):
    assert g[-1] == 1
    u = u[:]
    while len(u) >= len(g):
        c = u.pop()
        if c:
            for j, b in enumerate(reversed(g[:-1])):
                u[-1 - j] = (u[-1 - j] - b * c) % p
    return trim(u)


def mul(u, v, g, p):
    z = [0] * (len(u) + len(v))
    for i, c in enumerate(u):
        for j, b in enumerate(v):
            z[i + j] += c * b
    return rem([a % p for a in z], g, p)


def power(u, n, g, p):
    if n < 0:
        inverse = gf.gf_gcdex(u[::-1], g[::-1], p, ZZ)[0][::-1]
        assert mul(inverse, u, g, p) == [1]
        u = inverse
        n = -n
    r = [1]
    for _ in range(n):
        r = mul(u, r, g, p)
    return r


def pad(u, d):
    return u + [0] * (d - len(u))


def rref(rows, p):
    rows = [row[:] for row in rows]
    r = 0
    for i in range(len(rows[0])):
        j = next((j for j in range(r, len(rows)) if rows[j][i]), None)
        if j is None:
            continue
        rows[r], rows[j] = rows[j], rows[r]
        inv = pow(int(rows[r][i]), -1, p)
        rows[r] = [c * inv % p for c in rows[r]]
        for j, row in enumerate(rows):
            if j != r and row[i]:
                rows[j] = [(c - row[i] * v) % p for c, v in zip(row, rows[r])]
        r += 1
        if r == len(rows):
            break
    return rows, r


def param(h, a, p, rotate, exponent=1):
    """Convert the root divisor (or its rotation) to a graph over t."""
    d = len(h) - 1
    X = [0, 1]
    Y = [1, p - 1]
    Z = [a]
    if rotate:
        X, Y, Z = Y, Z, X
    x = power(mul(X, power(Z, -1, h, p), h, p), exponent, h, p)
    y = power(mul(Y, power(Z, -1, h, p), h, p), exponent, h, p)
    t = [(-c) % p for c in power(x, 13, h, p)]
    v = mul(power(x, 3, h, p), y, h, p)
    cols = [pad(power(t, i, h, p), d) for i in range(d + 1)] + [pad(v, d)]
    rows, _ = rref(list(map(list, zip(*cols))), p)
    assert [row[:d] for row in rows] == [
        [int(i == j) for j in range(d)] for i in range(d)
    ]
    g = [-row[d] % p for row in rows] + [1]
    w = trim([row[d + 1] for row in rows])
    assert power(w, 13, g, p) == rem([0, 0, 0, 1, p - 1], g, p)
    assert g[0] and sum(g) % p
    return g, w


def test(h, a, p, exponent=1, graph=param):
    """Can the difference be a multiple of a cusp difference?"""
    h = h[::-1]
    for f in [[1, 0], [1, p - 1]]:
        while len(h) > 1 and not rem(h, f[::-1], p):
            h = gf.gf_quo(h[::-1], f, p, ZZ)[::-1]
    if len(h) == 1:
        return True
    g, v = graph(h, a, p, False, exponent)
    l, w = graph(h, a, p, True, exponent)
    common = gf.gf_gcd(g[::-1], l[::-1], p, ZZ)
    assert rem(v, common[::-1], p) == rem(w, common[::-1], p)
    g = gf.gf_quo(g[::-1], common, p, ZZ)[::-1]
    l = gf.gf_quo(l[::-1], common, p, ZZ)[::-1]
    assert gf.gf_gcd(g[::-1], l[::-1], p, ZZ) == [1]
    d = len(g) - 1
    if not d:
        return True
    t = [0, 1]
    for k in range(13):
        # f=sum w_j P_j/g, w_j=v^j t^b vanishes to order >= k at zero
        # ord_inf(w_j)=-4j-13b
        rows = []
        vals = [[0] * d for _ in range(d + 1)]
        for j in range(13):
            b = (k - 3 * j + 12) // 13
            bound = d + (k - 4 * j) // 13 - b
            assert d - 2 <= bound <= d
            assert (bound == d) == (k == 0 and j == 0)
            inv = mul(power(v, -j, g, p), power(t, -b, g, p), g, p)
            val = mul(power(w, j, l, p), power(t, b, l, p), l, p)
            polys = [pad(mul(inv, [0] * i + [1], g, p), d) for i in range(d)] + [
                [0] * d
            ]
            if bound == d:
                polys[d] = g
            if bound == d - 2:
                rows.append([z[d - 1] for z in polys])
            for i, z in enumerate(polys):
                vals[i] = [
                    (x + y) % p for x, y in zip(vals[i], pad(mul(val, z, l, p), d))
                ]
        rows += list(map(list, zip(*vals)))
        rank = rref(rows, p)[1]
        # Cross-check with SymPy's finite-field row reduction.
        from sympy.polys.matrices import DomainMatrix
        from sympy import GF

        assert rank == DomainMatrix.from_list(rows, GF(p)).rank()
        if rank < d + int(k == 0):
            return True
    return False


def sieve(p):
    total = split = 0
    found = set()
    for a in range(p):
        for h, mirror in cases(p, a):
            assert a
            total += 1
            split += mirror
            if test(h, a, p):
                assert a == p - 1 and not mirror
                found.add(tuple(h))
    U = [1, p - 1, 0]
    G = [1, p - 1, 1]
    R = [1, p - 3, 8, p - 11, 8, p - 3, 1]
    GG = gf.gf_mul(G, G, p, ZZ)
    expected = [U, G, GG, R, gf.gf_mul(U, G, p, ZZ), gf.gf_mul(U, GG, p, ZZ)]
    assert found == set(map(tuple, expected))
    assert (total, split) == {41: (178, 50), 59: (266, 66)}[p]
    print(
        "Prime",
        p,
        ":",
        total,
        "cases including",
        split,
        "mirror splits. Six survivors.",
    )


def torsion():
    # L-polynomials from point counts for v^13=t^3(1-t).
    assert all(pow(41, n, 13) != 1 for n in range(1, 12))
    assert [i for i in range(1, 7) if pow(3, i, 13) == 1] == [3, 6]
    for g, count in [([1, 2, 0, 1], 55), ([1, 0, 2, 1, 0, 2, 1], 913)]:
        assert gf.gf_irreducible_p(g[::-1], 3, ZZ)
        q = 3 ** (len(g) - 1)
        points = 1
        for coords in itertools.product(range(3), repeat=len(g) - 1):
            t = trim(list(coords))
            one_minus_t = trim([(1 - coords[0]) % 3] + [-q_i % 3 for q_i in coords[1:]])
            value = mul(power(t, 3, g, 3), one_minus_t, g, 3)
            points += (
                1 if not value else 13 * (power(value, (q - 1) // 13, g, 3) == [1])
            )
        assert points == count
    a = (55 - 28) // 3
    b = (913 - 730 + 3 * a * a) // 6
    order = 1 + a + b + 27 * a + 729
    assert (a, b, order) == (9, 71, 1053)
    assert gcd(order, 41**6 + 1) == 13 and order % 41 and (41**6 + 1) % 3
    print("Torsion bound 13 verified.")


def jets():
    import sympy as s

    x, z = s.symbols("x z")
    F = x**13 + (1 - x) ** 13 - 1
    G = x * x - x + 1
    R = x**6 - 3 * x**5 + 8 * x**4 - 11 * x**3 + 8 * x * x - 3 * x + 1
    assert s.expand(F - 13 * x * (x - 1) * G**2 * R) == 0
    A = s.rem(F.diff(x, 2) / 2, G, x)
    B = s.rem(F.diff(x, 3) / 6, G, x)
    assert A == 78 and B == 286 - 572 * x
    for p in (41, 59):
        assert s.Poly(x * (x - 1) * G * R, x, modulus=p).is_sqf
        assert s.Poly(G, x, modulus=p).is_irreducible
    Q = s.Rational
    for (i, j, k), row in [
        ((3, 1, 9), (-Q(1, 13), Q(3, 26), 1 - 2 * x)),
        ((9, 3, 1), (0, -Q(1, 13), 0)),
    ]:
        c = -(x ** (i - 1)) * (1 - x) ** (j - 1) * (-1) ** (13 - k)
        U = sum(c.subs(x, r) / F.diff(x).subs(x, r) for r in (0, 1))
        D = s.rem(c.diff(x) / A - B * c / A**2, G, x)
        V = s.expand(D + D.subs(x, 1 - x))
        W = s.rem(c - c.subs(x, 1 - x), G, x)
        assert (U, V, W) == row
    # First two terms at the cusp. Here z stands for the 13th power.
    h = (1 + z) ** Q(1, 13)
    assert s.series((13 * (h - 1) / z) ** Q(1, 12), z, 0, 2).removeO() == 1 - z / 26
    for i, j, k in [(3, 1, 9), (1, 9, 3), (9, 3, 1), (6, 2, 5), (2, 5, 6), (5, 6, 2)]:
        assert i + j + k == 13 and (i - 3 * j) % 13 == 0
        assert Q(1, 26) + Q(j - 13, 13 * (k + 13)) == Q(j - i, 26 * (k + 13))
    # Verify the power sum alternatives directly in Z[zeta_12].
    phi = z**4 - z**2 + 1
    powers = [s.rem(z**i, phi, z) for i in range(12)]
    for d in (2, 4, 6):
        for subset in itertools.combinations(range(12), d):

            def S(k):
                return sum(powers[(i * k) % 12] for i in subset)

            if all(S(k) == 0 for k in (1, 2, 3, 5, 6, 9)):
                assert S(4) != 0 and S(14) == 0 and S(16) == S(4)
    print("Local coefficients and twelfth-root alternatives verified.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    torsion()
    jets()
    sieve(41)
    sieve(59)
