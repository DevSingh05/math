"""Divisor-class sieve at 43 and 47 for exponent 20."""

from local13 import gf, ZZ, comb, itertools, rref
from powers import basis, X, Y, Z, s
from functools import lru_cache


def candidates(f, p, reflection=1):
    fs = gf.gf_factor(f, p, ZZ)[1]
    whole = gf.gf_monic(f, p, ZZ)[1]
    check = [1]
    for g, e in fs:
        assert gf.gf_irreducible_p(g, p, ZZ)
        if reflection == 0:
            assert e == 1
        for _ in range(e):
            check = gf.gf_mul(check, g, p, ZZ)
    assert check == whole
    for powers in itertools.product(*(range(e + 1) for g, e in fs)):
        d = sum(e * (len(g) - 1) for e, (g, _) in zip(powers, fs))
        if d not in (4, 6, 8, 10):
            continue
        h = [1]
        for e, (g, _) in zip(powers, fs):
            for _ in range(e):
                h = gf.gf_mul(h, g, p, ZZ)
        sh = gf.gf_compose(h, [p - 1, reflection], p, ZZ)
        if h == sh:
            yield h, True
        if d == 10 and gf.gf_mul(h, sh, p, ZZ) == whole:
            yield h, False


@lru_cache(None)
def comps(d, fixed):
    spaces = []
    for i, j in itertools.product(range(5), repeat=2):
        if fixed and i != j:
            continue
        if not fixed and (i + j) % 5:
            continue
        U, h, n = basis(d, i, j, fixed)
        if not U or 4 * n < d:
            continue
        mons = [s.Poly(g, X, Y, Z).terms() for g in U]
        assert all(int(w) == w for g in mons for _, w in g)
        spaces.append((i, j, mons))
    return spaces


def test(H, fixed, m, p):
    d = len(H) - 1
    x = [1, 0]
    y = [p - 1, 1]
    for i, j, space in comps(d, fixed):
        rows = []
        for g in space:
            v = []
            for (a, b, c), w in g:
                term = gf.gf_mul(
                    gf.gf_pow_mod(x, 4 * a, H, p, ZZ),
                    gf.gf_pow_mod(y, 4 * b, H, p, ZZ),
                    p,
                    ZZ,
                )
                v = gf.gf_add(
                    v, gf.gf_mul_ground(term, int(w) * pow(m, c, p) % p, p, ZZ), p, ZZ
                )
            v = gf.gf_rem(v, H, p, ZZ)
            rows.append([0] * (d - len(v)) + v)
        if rref(rows, p)[1] < len(rows):
            return True
    return False


def pole_test(H, fixed, p):
    d = len(H) - 1
    # s0 rational point s0^5=-1/2. others one orbit of four.
    s0 = next(i for i in range(p) if (2 * i**5 + 1) % p == 0)
    n = len(gf.gf_gcd([1, 0, 0, 0, (-s0) % p], H, p, ZZ)) - 1
    assert (d - n) % 4 == 0
    u, t = s.symbols("u t")
    for i, j, space in comps(d, fixed):
        rows = []
        for g in space:
            # Tangent expansion on X^5+Y^5=2u^5 through order three.
            poly = s.Poly(
                sum(
                    w * (u * (1 + t)) ** a * (u * (1 - t - 4 * t**2 - 16 * t**3)) ** b
                    for (a, b, c), w in g
                ),
                t,
            )
            row = [int(poly.nth(l).subs(u, s0)) % p for l in range(n)]
            for l in range((d - n) // 4):
                z = s.rem(poly.nth(l), sum(s0**b * u ** (4 - b) for b in range(5)), u)
                row.extend(int(s.expand(z).coeff(u, b)) % p for b in range(4))
            rows.append(row)
        if rref(rows, p)[1] < len(rows):
            return True
    return False


def cusp(H, p):
    x = s.Symbol("x")
    h = s.Poly.from_list(H, x, modulus=p)
    assert h.is_sqf
    for k in range(1, 4):
        for j in range(1, 5 - k):
            y = s.Poly((1 - x) ** (4 * j), x, modulus=p) * s.Poly(
                x ** (4 * (j + k)), x, modulus=p
            ).invert(h)
            if (y * h.diff()).rem(h).nth(h.degree() - 1):
                return True
    return False


def check(p):
    found = []
    unit = zero = poles = 0
    for m in sorted({pow(a, 4, p) for a in range(p)}):
        f = (
            [2]
            + [(-1) ** i * comb(20, i) % p for i in range(19, 0, -1)]
            + [(1 + m**5) % p]
        )
        for H, fix in candidates(f, p):
            if m:
                unit += 1
                if test(H, fix, m, p):
                    found.append((m, len(H) - 1, fix))
            else:
                zero += 1
                assert cusp(H, p)
    assert s.n_order(p, 5) == 4
    for H, fix in candidates([2] + [0] * 19 + [1], p, 0):
        poles += 1
        assert not pole_test(H, fix, p)
    expected = {
        43: (70, 11, 7, [(31, 8, True)]),
        47: (96, 7, 11, [(21, 4, True), (21, 6, True)]),
    }
    assert (unit, zero, poles, sorted(found)) == expected[p]
    print(p, unit, zero, poles, sorted(found))
    return {d for m, d, fix in found}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    t = s.Symbol("t")
    m = s.Symbol("m")
    r = t**4 + (1 - t) ** 4
    d = t**4 * (1 - t) ** 4
    assert (
        s.expand(
            ((m - m * r) ** 2 + 4 * m**2 * d) ** 2
            - m**2 * d * (12 * m + 4 * m * r) ** 2
        )
        == 0
    )
    for u, v in itertools.permutations([-1, s.I, -s.I], 2):
        x = s.cancel((1 - v) / (u - v))
        assert s.expand(-(x**20) - (1 - x) ** 20) in (1023, s.Rational(1, 512))
    assert s.rem((1 + t) ** 5 + (1 - t - 4 * t**2 - 16 * t**3) ** 5 - 2, t**4, t) == 0
    assert check(43) == {8}
    assert check(47) == {4, 6}
