"""Checks for PlusOne.md. Requires Python and SymPy; no floating arithmetic."""

from itertools import product
from sympy import symbols, expand, rem, Poly, diff, factor


def check():
    a, y, z, A, B, C, T, u, v, e2, e3, p2, p3, D = symbols(
        "a y z A B C T u v e2 e3 p2 p3 D"
    )
    # Upper bounds from first-difference signs in the two trace comparisons.
    bits = (0, 1)
    for t, w in product(bits, repeat=2):
        for c0, cf, cg, c2f, c2g, cfg in product(bits, repeat=6):
            term = c0 - t * cf + t * cg + (t - 1 + w) * c2f + (1 - w) * c2g - t * cfg
            assert -2 <= term <= 3
    # Grid product through the first three powers, both choices of p_2.
    for t, bit, p, q in product(bits, repeat=4):
        g = 1 + t * z + (1 - bit - t * p) * z * z + e3 * z**3
        V = y + p * y * y + q * y**3
        H1, H2 = 1 - t, bit
        H3 = 1 - t * H2 - (1 - bit) * H1 - t * q - 2 * (1 - bit - t * p) * p - e3
        H = 1 + H1 * y + H2 * y * y + H3 * y**3
        assert rem(g.subs(z, V) * H - 1 - y - y * y - y**3, y**4, y) == 0
        r1 = 1 - a
        r2 = 1 - a * (r1 + p)
        r3 = 1 - a * (r2 + p * r1 + q)
        assert (
            rem(
                (1 + a * V) * (1 + r1 * y + r2 * y * y + r3 * y**3)
                - 1
                - y
                - y * y
                - y**3,
                y**4,
                y,
            )
            == 0
        )
        # For p=1, the bound in (7) can hold at D>=3 only in one case.
        if p:
            expr = expand(
                (bit + (D + 3) * (H1 + q) + (D + 3) * (D + 2) / 2) - (H1 + D + 3)
            )
            coefficients = Poly(expr, D).all_coeffs()
            assert all(c >= 0 for c in coefficients) and coefficients[-2] > 0
            assert (coefficients[-1] == 0) == (t == 1 and bit == q == 0)
    # All nonbinary choices in the first-deviation comparison at w.
    for D0 in range(3, 8):
        allowed = set()
        for i0 in range(D0 - 2, D0 + 1):
            rest = [i for i in range(D0 - 2, D0 + 1) if i != i0]
            for x, y0 in product(bits, repeat=2):
                if x == y0:
                    continue
                sgn, rem0 = divmod(y0 - x, rest[1] - rest[0])
                if rem0 or sgn < 1:
                    continue
                H = x - rest[0] * sgn
                allowed.add((i0, H))
        assert allowed == {(D0, 2 - D0), (D0 - 2, 1 - D0)}
    # The final integer interval bounds as sums of positive terms on (0,1).
    R0 = a - a * a - a**4
    R1 = 2 * a - a * a + a**3 - a**4
    assert expand(R0 + 1 - (a * (1 - a) + (1 - a**4))) == 0
    assert expand(1 - R0 - ((1 - a) + a**2 + a**4)) == 0
    assert expand(R1 - (a * (2 - a) + a**3 * (1 - a))) == 0
    assert expand(2 - R1 - ((1 - a) * (2 - a**3) + a * a)) == 0
    assert (a**4 - a**3 + a**2 - 2 * a + 1).subs(a, 1) == 0
    assert expand(1 - a - a**3 + a**4 - (1 - a) * (1 - a**3)) == 0
    print(
        "PlusOne: trace bounds, grid weights, top-coordinate and quartic identities passed."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O.")
    check()
