"""Exact sieve for the degree-19 cyclic quotient. Requires local13.py."""

import itertools
from math import comb, gcd
from local13 import gf, ZZ, power, mul, pad, rem, rref, trim


def cases(p, a):
    f = [(-1) ** i * comb(19, i) % p for i in range(18, 0, -1)] + [(1 + a**19) % p]
    fs = gf.gf_factor(f, p, ZZ)[1]
    check = [1]
    for g, e in fs:
        assert gf.gf_irreducible_p(g, p, ZZ)
        for _ in range(e):
            check = gf.gf_mul(check, g, p, ZZ)
    assert check == gf.gf_monic(f, p, ZZ)[1]
    for powers in itertools.product(*(range(e + 1) for g, e in fs)):
        d = sum(e * (len(g) - 1) for e, (g, _) in zip(powers, fs))
        if d not in (2, 4, 6, 8, 9):
            continue
        h = [1]
        for e, (g, _) in zip(powers, fs):
            for _ in range(e):
                h = gf.gf_mul(h, g, p, ZZ)
        sh = gf.gf_compose(h, [p - 1, 1], p, ZZ)
        mirror = d == 9 and gf.gf_mul(h, gf.gf_monic(sh, p, ZZ)[1], p, ZZ) == check
        if h == sh or mirror:
            yield h, mirror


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
    t = [(-c) % p for c in power(x, 19, h, p)]
    v = mul(power(x, 7, h, p), y, h, p)
    cols = [pad(power(t, i, h, p), d) for i in range(d + 1)] + [pad(v, d)]
    rows, _ = rref(list(map(list, zip(*cols))), p)
    assert [row[:d] for row in rows] == [
        [int(i == j) for j in range(d)] for i in range(d)
    ]
    g = [-row[d] % p for row in rows] + [1]
    w = trim([row[d + 1] for row in rows])
    assert power(w, 19, g, p) == rem([0] * 7 + [1, p - 1], g, p)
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
    for k in range(19):
        # f=sum w_j P_j/g, w_j=v^j t^b vanishes to order >= k at zero
        # ord_inf(w_j)=-8j-19b
        rows = []
        vals = [[0] * d for _ in range(d + 1)]
        for j in range(19):
            b = (k - 7 * j + 18) // 19
            bound = d + (k - 8 * j) // 19 - b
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


def check_local():
    import sympy as s

    x = s.Symbol("x")
    F = x**19 + (1 - x) ** 19 - 1
    G = x * x - x + 1
    A = s.rem(F.diff(x, 2) / 2, G, x)
    B = s.rem(F.diff(x, 3) / 6, G, x)
    assert A == 171 and B == 969 - 1938 * x
    assert s.Poly(G, x, modulus=59).is_irreducible
    assert s.Poly(s.cancel(F / G), x, modulus=59).is_sqf
    Q = s.Rational
    for (i, j, k), expected in [
        ((7, 1, 11), (-Q(1, 19), -Q(2, 57), 0)),
        ((1, 11, 7), (Q(1, 19), -Q(1, 57), 1 - 2 * x)),
    ]:
        c = -(x ** (i - 1)) * (1 - x) ** (j - 1) * (-1) ** (19 - k)
        U = sum(c.subs(x, r) / F.diff(x).subs(x, r) for r in (0, 1))
        D = s.rem(c.diff(x) / A - B * c / A**2, G, x)
        V = s.expand(D + D.subs(x, 1 - x))
        W = s.rem(c - c.subs(x, 1 - x), G, x)
        assert (U, V, W) == expected
    assert s.n_order(59, 18) == 6 and s.n_order(2, 19) == s.n_order(67, 19) == 18
    assert gcd(2**9 + 1, 67**9 + 1) == 19 and (2**9+1)%67
    triples = [
        (7 * j % 19, j, 19 - j - 7 * j % 19)
        for j in range(1, 19)
        if j + 7 * j % 19 < 19
    ]
    assert len(triples) == 9 and all((j, k, i) in triples for i, j, k in triples)
    assert {k for i, j, k in triples} == {1, 2, 3, 4, 6, 7, 9, 11, 14}
    assert gcd(5, 18) == 1 and 2 * 13 % 18 == 8 and gcd(13, 18) == 1


def main():
    check_local()
    total = split = 0
    found = set()
    p = 59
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
    GG = gf.gf_mul(G, G, p, ZZ)
    expected = [U, G, GG, gf.gf_mul(U, G, p, ZZ), gf.gf_mul(U, GG, p, ZZ)]
    assert found == set(map(tuple, expected))
    assert (total, split) == (334, 62)
    print(
        "Exponent 19: 334 reductions including 62 reflected splits, five local cases and the pole test passed."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
