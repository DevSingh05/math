"""Exact certificates for exponent 16. Run with Python 3 and SymPy."""

import sympy as s


def check():
    x, t, m, h = s.symbols("x t m h")
    r = 2 * t**2 - 1
    q = r**2 - m**2
    numerator = r**2 + m**2 - 2 * (1 + t) ** 4
    f = s.expand((r**2 - 2 * (1 + t) ** 4) ** 2 - 2 * (1 + t) ** 8 + m**4)
    assert s.expand(f.subs(t, x * (1 - x) - 1) - x**16 - (1 - x) ** 16 - m**4) == 0
    assert (
        s.expand(
            f
            - (
                8
                * t**2
                * (
                    (t**3 / 2) ** 2
                    - 6 * t**5
                    - 7 * t**4
                    + 14 * t**3
                    + 30 * t**2
                    + 20 * t
                    + 5
                )
                + m**4
                - 1
            )
        )
        == 0
    )
    for i in range(2, 8):
        assert s.multiplicity(2, int(f.coeff(t, i))) >= 1 + s.Rational(8 - i, 3)
    assert all((u**16 - 1) % 64 == 0 for u in range(1, 64, 2))
    for u in (-1, s.I, -s.I):
        for v in (-1, s.I, -s.I):
            if u != v:
                b = s.cancel((1 - v) / (u - v))
                assert s.expand(b**16 + (1 - b) ** 16) in (257, s.Rational(1, 128))
    assert s.expand(f - f.subs(t, -t) - 32 * t**3 * (10 - 3 * t**2) * (t**2 + 1)) == 0
    for T, value in [(-1, 257), (s.Rational(10, 3), s.Rational(78719, 81))]:
        assert s.rem(f, t**2 - T, t) == m**4 + value
    L = (m - 1) * (m + 1)
    M = (9 * m - 1) * (9 * m + 1) * (m * m - 14 * m + 1) * (m * m + 14 * m + 1)
    assert s.expand(s.resultant(f, q, t) - 16 * (L * M) ** 2) == 0
    P = m**8 + 1364 * m**4 - 1
    W = m**16 - 15704770004 * m**12 - 199764994 * m**8 - 15004 * m**4 + 1
    disc = s.discriminant(s.resultant(f, numerator - h * q, t), h)
    expected = (
        2**191
        * m**48
        * L**15
        * M**14
        * (m * m + 1)
        * (m**4 + 257) ** 2
        * (8 * m**4 + 577) ** 2
        * (2048 * m**4 + 577) ** 2
        * P
        * W
    )
    assert s.expand(disc - expected) == 0
    for factor in [L, M, P, W]:
        assert set(s.ground_roots(factor.subs(m, x**4))) <= {-1, 1}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check()
    print(
        "Exponent 16: Newton polygon, fourth-power map, line and pencil checks passed."
    )
