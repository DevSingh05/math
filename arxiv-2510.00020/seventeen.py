"""Local, discriminant and trace checks for the reflected split at 17."""

from itertools import product
from math import gcd
import sympy as s


def check():
    x = s.Symbol("x")
    F = s.expand(x**17 + (1 - x) ** 17)
    assert s.LC(F, x) == 17 and F.subs(x, s.Rational(1, 2)) == s.Rational(1, 2**16)
    G = x**2 - x + 1
    for p in [2, 17]:
        assert all((r * r - r + 1) % p for r in range(p))
    for r in [0, 1]:
        assert s.Poly(F + r, x, modulus=2) == s.Poly(x**16 + x + 1 + r, x, modulus=2)
    for f in (x**16 + x + 1, x**16 + x):
        h = s.Poly(f, x, modulus=2)
        assert h.is_sqf
        factors = h.factor_list()[1]
        assert any(
            g.degree() > 1 and s.Poly(g.as_expr().subs(x, 1 - x), x, modulus=2) == g
            for g, _ in factors
        )
    assert pow(2, 4, 17) == 16
    f = s.Poly((F - 1).expand() / 17, x, domain=s.ZZ)
    assert f.rem(s.Poly(G, x, domain=s.ZZ)).is_zero
    assert s.gcd(f.diff().set_modulus(17), s.Poly(G, x, modulus=17)).degree() == 0

    # Transform y^2=x(x+P)(x+D) at two and calculate its minimal invariants.
    P, D, X, Y = s.symbols("P D X Y")
    old = (8 * Y + 4 * X) ** 2 - 4 * X * (4 * X + P) * (4 * X + D)
    new = Y**2 + X * Y - X**3 - (P + D - 1) * X**2 / 4 - P * D * X / 16
    assert s.expand(old - 64 * new) == 0
    b2, b4, b6, b8 = P + D, P * D / 8, 0, -((P * D / 16) ** 2)
    delta = -(b2**2) * b8 - 8 * b4**3 - 27 * b6**2 + 9 * b2 * b4 * b6
    assert s.expand(256 * delta - (P * D * (P - D)) ** 2) == 0
    assert s.expand(b2**2 - 24 * b4 - P**2 + P * D - D**2) == 0
    assert (2 * (-7) - 8) % 17 and 16 % 17 and 17 - 7 >= 4

    def genus(n):
        primes = s.factorint(n)
        index = s.prod(p + 1 for p in primes)
        e2 = sum((j * j + 1) % n == 0 for j in range(n))
        e3 = sum((j * j + j + 1) % n == 0 for j in range(n))
        c = sum(s.totient(gcd(d, n // d)) for d in s.divisors(n))
        return 1 + s.Rational(index, 12) - s.Rational(e2, 4) - s.Rational(e3, 3) - c / 2

    assert [genus(j) for j in (1, 2, 17, 34)] == [0, 0, 1, 3]
    # LMFDB 34.a1: [1,0,0,-113,-329].
    points = 1 + sum(
        (y * y + x * y - x**3 + 113 * x + 329) % 3 == 0
        for x, y in product(range(3), repeat=2)
    )
    assert 4 - points == -2
    assert all((v + 2) % 17 for v in (0, 4, -4))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check()
    print(
        "Exponent 17: fixed factors, Frey model, dimensions and trace obstruction passed."
    )
