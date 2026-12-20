"""Exponent 39 via the degree 13 quotient."""

from itertools import product
from math import comb
from local13 import gf, ZZ, test, param, rem, pad, power, mul
from sympy import Poly, Symbol, cancel, Rational, series


def cases39(p, a):
    f = [(-1) ** i * comb(39, i) % p for i in range(38, 0, -1)] + [(1 + a**39) % p]
    fs = gf.gf_factor(f, p, ZZ)[1]
    check = [1]
    for g, e in fs:
        assert gf.gf_irreducible_p(g, p, ZZ)
        for _ in range(e):
            check = gf.gf_mul(check, g, p, ZZ)
    assert check == gf.gf_monic(f, p, ZZ)[1]
    for powers in product(*(range(e + 1) for g, e in fs)):
        d = sum(e * (len(g) - 1) for e, (g, _) in zip(powers, fs))
        if d not in (4, 6, 8, 10, 12, 14, 16, 18, 19):
            continue
        h = [1]
        for e, (g, _) in zip(powers, fs):
            for _ in range(e):
                h = gf.gf_mul(h, g, p, ZZ)
        sh = gf.gf_monic(gf.gf_compose(h, [p - 1, 1], p, ZZ), p, ZZ)[1]
        if (
            d != 19
            and h == sh
            or d == 19
            and gf.gf_mul(h, sh, p, ZZ) == gf.gf_monic(f, p, ZZ)[1]
        ):
            yield h


def cube_graph(h, a, p, rotate, exponent):
    """At a=21 the two roots of x^2-x+1 have the same image.
    Use a double point on the selected branch there, interpolated by CRT.
    """
    if exponent == 3 and p == 41 and a == 21 and not rem(h, [1, p - 1, 1], p):
        factor = [1, p - 1, 1]
        rest = gf.gf_quo(h[::-1], factor, p, ZZ)[::-1]
        g, v = param(rest, a, p, rotate, exponent)
        X, Y, Z = p - 1, p - 1, pow(a, 3, p)
        if rotate:
            X, Y, Z = Y, Z, X
        t = (-pow(X * pow(Z, -1, p), 13, p)) % p
        w = X**3 * Y * pow(Z, -4, p) % p
        assert pow(w, 13, p) == t**3 * (1 - t) % p
        derivative = (3 * t**2 - 4 * t**3) * pow(13 * w**12, -1, p) % p
        L = [t * t % p, (-2 * t) % p, 1]
        residual = rem([(w - derivative * t) % p, derivative], L, p)
        diff = [(x - y) % p for x, y in zip(pad(residual, 2), pad(rem(v, L, p), 2))]
        corr = mul(diff, power(g, -1, L, p), L, p)
        G = gf.gf_mul(g[::-1], L[::-1], p, ZZ)[::-1]
        W = gf.gf_add(v[::-1], gf.gf_mul(g[::-1], corr[::-1], p, ZZ), p, ZZ)[::-1]
        assert power(W, 13, G, p) == rem([0, 0, 0, 1, p - 1], G, p)
        return G, W
    return param(h, a, p, rotate, exponent)


def trace(poly, H):
    d = H.degree()
    v = poly.rem(H)
    value = int((v * H.diff()).rem(H).nth(d - 1)) % 41
    x = H.gens[0]
    assert (
        value
        == sum(int((v * Poly(x**j, x, modulus=41)).rem(H).nth(j)) for j in range(d))
        % 41
    )
    return value


def local_checks(a, h):
    x = Symbol("x")

    def P(f):
        return Poly(f, x, modulus=41)

    H = Poly.from_list(h, x, modulus=41)
    assert H.degree() in (12, 14)
    if a == 0:
        assert P(x**39 + (1 - x) ** 39).is_sqf
        b = P((1 - x) ** 6) * P(x**21).invert(H)
        assert trace(b, H) == 26
    else:
        assert a == 40
        f = P(x**39 + (1 - x) ** 39 - 1)
        assert f.is_sqf
        if H.degree() == 14:
            H = H.exquo(P(x * (x - 1)))
        assert H.degree() == 12
        assert P(cancel(x**12 * H.as_expr().subs(x, (x - 1) / x))).rem(H).is_zero

        def slope(i, j, k):
            return trace(
                P(-3 * x ** (3 * i - 1) * (1 - x) ** (3 * j - 1) * (-1) ** (13 - k))
                * f.diff().invert(H),
                H,
            )

        assert (slope(3, 1, 9), slope(1, 9, 3)) == (32, 6)


def check_pole():
    assert all(pow(41, k, 19) != 1 for k in range(1, 18))
    t = Symbol("t")
    assert Poly(sum(t**j for j in range(19)), t, modulus=41).is_irreducible
    H = (1 + t) ** Rational(1, 39)
    assert (
        series((39 * (H - 1) / t) ** Rational(1, 38), t, 0, 2).removeO() == 1 - t / 78
    )
    for i, j, k in [(2, 5, 6), (5, 6, 2), (6, 2, 5)]:
        assert Rational(1, 78) + Rational(3 * j - 39, 39 * (3 * k + 39)) == Rational(
            3 * (j - i), 78 * (3 * k + 39)
        )
        assert (3 * k + 39) % 41 and (j - i) % 41
        assert ((3 * k + 39) % 19 == 0) == (k == 6)


def main():
    p = 41
    check_pole()
    total = mirrors = 0
    found = []
    for a in range(p):
        for h in cases39(p, a):
            total += 1
            mirrors += len(h) == 20
            if not a or test(h, a, p, 3, graph=cube_graph):
                local_checks(a, h)
                found.append((a, len(h) - 1))
    assert (total, mirrors) == (316, 44)
    assert sorted(found) == [(0, 12), (0, 14), (40, 12), (40, 14)]
    print("Exponent 39: 316 reductions including 44 reflected products checked.")
    print("Local obstructions passed for", sorted(found), "and for poles at 41.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
