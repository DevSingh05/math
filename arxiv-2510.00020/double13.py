"""Exponent 26 certificate. Run beside local13.py with Python 3 and SymPy."""

from itertools import product
from sympy import Poly, Symbol, cancel
from sympy.polys import galoistools as gf
from sympy.polys.domains import ZZ
from local13 import test

p = 41
x = Symbol("x")


def cases26(f):
    f = [int(c) % p for c in f.all_coeffs()]
    fs = gf.gf_factor(f, p, ZZ)[1]
    check = [1]
    for g, e in fs:
        assert gf.gf_irreducible_p(g, p, ZZ)
        for _ in range(e):
            check = gf.gf_mul(check, g, p, ZZ)
    assert check == gf.gf_monic(f, p, ZZ)[1]
    for powers in product(*(range(e + 1) for g, e in fs)):
        d = sum(e * (len(g) - 1) for e, (g, _) in zip(powers, fs))
        if d not in (4, 6, 8, 10, 12):
            continue
        h = [1]
        for e, (g, _) in zip(powers, fs):
            for _ in range(e):
                h = gf.gf_mul(h, g, p, ZZ)
        if h == gf.gf_compose(h, [p - 1, 1], p, ZZ):
            yield h


def slope(f, H, i, j):
    """Trace via Lagrange interpolation in the squarefree root algebra."""
    c = Poly(-2 * x ** (2 * i - 1) * (1 - x) ** (2 * j - 1), x, modulus=p)
    v = (c * f.diff().invert(H)).rem(H)
    coeff = int((v * H.diff()).rem(H).nth(H.degree() - 1)) % p
    # Independent trace of multiplication by v in the power basis.
    assert (
        coeff
        == sum(
            int((v * Poly(x**k, x, modulus=p)).rem(H).nth(k)) for k in range(H.degree())
        )
        % p
    )
    return coeff


def sieve26():
    assert all(pow(p, k, 13) != 1 for k in range(1, 12))
    # Denominators. Opposite roots give a single pair, and the other 12 pairs
    # are one Frobenius orbit.
    assert sorted(
        (len(g) - 1, e) for g, e in gf.gf_factor([2] + [0] * 12 + [1], p, ZZ)[1]
    ) == [(1, 1), (12, 1)]
    total = 0
    rows = []
    for a in range((p + 1) // 2):
        f = Poly(x**26 + (1 - x) ** 26 + a**26, x, modulus=p)
        for h in cases26(f):
            total += 1
            assert a
            if not test(h, a, p, 2):
                continue
            assert a == 1 and f.is_sqf
            H = Poly.from_list(h, x, modulus=p)
            d = H.degree()
            rotated = cancel(x**d * H.as_expr().subs(x, (x - 1) / x))
            assert Poly(rotated, x, modulus=p).rem(H).is_zero
            v, w = slope(f, H, 3, 1), slope(f, H, 1, 9)
            assert v != w
            rows.append((d, v, w))
    assert total == 124
    assert sorted(rows) == [
        (6, 3, 34),
        (6, 29, 16),
        (8, 7, 38),
        (8, 22, 15),
        (12, 31, 10),
        (12, 32, 9),
    ]
    print(
        "Exponent 26: 124 cases passed through sieve. Final local checks:", sorted(rows)
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    sieve26()
