"""Finite certificates for the 2-adic exponent-18 argument."""

from fractions import Fraction as Fr

F = [1, -18, 135, -546, 1287, -1782, 1386, -540, 81, -2]


def evaluate(f, x):
    v = 0
    for c in f[::-1]:
        v = v * x + c
    return v


def rem(f, b, c, m):
    r, s = 0, 0
    for g in f[::-1]:
        r, s = (g - c * s) % m, (r - b * s) % m
    return r, s


def lift(f, b, c, M):
    m = 2
    while m < M:
        opts = [
            (i, j)
            for i in (b, b + m)
            for j in (c, c + m)
            if rem(f, i, j, 2 * m) == (0, 0)
        ]
        assert len(opts) == 1
        b, c = opts[0]
        m *= 2
    return b, c


def linear(f, x, M):
    m = 2
    while m < M:
        opts = [t for t in (x, x + m) if evaluate(f, t) % (2 * m) == 0]
        assert len(opts) == 1
        x = opts[0]
        m *= 2
    assert evaluate(f, x) % M == 0
    return x


def series(unit):
    # x^4-x = 3 y^3
    def mul(f, g):
        return [sum(f[i] * g[n - i] for i in range(n + 1)) for n in range(len(f))]

    x = [unit] + [0] * 20
    for n in range(1, len(x)):
        x2 = mul(x, x)
        x[n] = Fr(3 * (n == 1) - mul(x2, x2)[n], 4 * unit - 1)
    assert [a - b for a, b in zip(mul(mul(x, x), mul(x, x)), x)] == [0, 3] + [0] * (
        len(x) - 2
    )
    c = [3 * (i + 1) * v for i, v in enumerate(x[1:])]
    d = mul(c, x)
    return [
        {3 * i + k: Fr(v, 3 * i + k) for i, v in enumerate(L)}
        for L, k in [(c, 1), (d, 1), (c, 2)]
    ]


s0, s1 = series(0), series(1)


def integral(s, trace):
    return [sum(c * trace(i) for i, c in f.items()) for f in s]


def mod(v, m):
    return v.numerator * pow(v.denominator, -1, m) % m


def generator(m):
    x = linear([8, 9, 6, 1], 0, m)
    y = 2 * (x + 1) * pow(x + 3, -1, m) % m
    tr = [3, 6, 24]
    for i in range(3, 65):
        tr.append(6 * tr[-1] - 6 * tr[-2] + 4 * tr[-3])
    return [
        v + w
        for v, w in zip(
            integral(s0, lambda n: y**n), integral(s1, lambda n: tr[n] - y**n)
        )
    ]


def pair(a, m):
    f = F[:]
    f[0] += a**18
    b, c = lift(f, 0, 0, m)
    # y=a^2 u^2/(1-6u+9u^2-2u^3)
    r, s = rem([1, -6, 9, -2], b, c, m)
    norm = (r * r - b * r * s + c * s * s) % m
    y, v = rem([0, 0, a * a * (r - s * b), -s * a * a], b, c, m)
    y, v = y * pow(norm, -1, m) % m, v * pow(norm, -1, m) % m
    t, n = (2 * y - b * v) % m, (y * y - b * y * v + c * v * v) % m
    tr = [2, t]
    for i in range(2, 65):
        tr.append(t * tr[-1] - n * tr[-2])
    return integral(s1, lambda j: tr[j])


def pole(a, m):
    f = F[:]
    f[0] += a**18
    z = linear(f[::-1], 0, m)
    t = -(a**4) * z * z
    return [-Fr(t**5, 5), -Fr(3 * t * t, 2), -3 * t]


def algebra():
    import sympy as s

    u, x, a = s.symbols("u x a")
    f = sum(c * u**i for i, c in enumerate(F))
    B = 1 - 6 * u + 9 * u**2 - 2 * u**3
    assert s.expand(f.subs(u, x * (1 - x)) - x**18 - (1 - x) ** 18) == 0
    assert s.expand(f - B**3 + 3 * u**6 * B) == 0
    X = -(a**6) / B
    Y = a**2 * u**2 / B
    assert s.cancel((X**4 - X - 3 * Y**3) * B**4 - a**6 * (f + a**18)) == 0
    for eps, h, g, residue in [
        (0, u + 1, u**3 + u**2 + 1, 2 * u**2),
        (1, u, u**3 + u + 1, 2 * u**2 + 2),
    ]:
        assert s.Poly(f + eps - (h * g) ** 2, u, modulus=2).is_zero
        assert s.Poly(g, u, modulus=2).is_irreducible
        assert s.rem(f + eps, h, u, domain=s.ZZ) % 4 == 2
        assert s.Poly(s.rem(f + eps, g, u, domain=s.ZZ) - residue, u, modulus=4).is_zero
        assert (
            s.gcd(s.Poly(residue / 2, u, modulus=2), s.Poly(g, u, modulus=2)).degree()
            == 0
        )
    assert all((r**18 - r % 2) % 4 == 0 for r in range(4))
    assert (
        s.gcd(s.Poly(x**6 - 1, x), s.Poly(x**18 + (1 - x) ** 18 + 1, x)).degree() == 0
    )


def check():
    algebra()
    M = 2**16
    assert [mod(v, 16) for v in generator(M)] == [2, 10, 12]
    assert [mod(v, 8) for v in pair(1, M)] == [0, 0, 4]
    for a, expected in [(3, [10, 10]), (7, [10, 10])]:
        L = [mod(Fr(x + y, a * a - 1), 16) for x, y in zip(pair(a, M), pole(a, M))]
        assert L[:2] == expected
    assert all((v * 8) % 16 == 0 for v in (2, 10))
    print(
        "Exponent 18: folded and Picard maps, local factors and all three logarithm tests passed."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check()
