"""Exact rational checks for Six15.md. Python 3 and SymPy."""

from itertools import product
from math import comb, prod
import sympy as S


def eq(f, g):
    assert S.cancel(f - g) == 0, S.factor(f - g)


def positive(f, variables):
    """Positive on [0,1)^d with first coordinate positive.

    Transform t_i to X_i/(1+X_i) and clear positive denominators.
    """
    f = S.Poly(S.cancel(f), *variables)
    degrees = f.degree_list()
    terms = f.terms()
    for J in product(*(range(n + 1) for n in degrees)):
        v = sum(
            c
            * prod(
                comb(n - h, k - h) if h <= k else 0 for n, h, k in zip(degrees, I, J)
            )
            for I, c in terms
        )
        assert v >= 0
        if J == (degrees[0],) + (0,) * (len(J) - 1):
            assert v > 0


def low():
    a, y, z = S.symbols("a y z")
    b = 1 - a
    d = b - a
    t = 1 - a * b
    x = t - y
    p = 1 - a * y - b * x
    w = p - z
    s = 1 - a * w - b * z - x * y
    E = S.expand(b * s + x * w + y * z - 1)
    eq(E.subs(z, p), -a + (y - b**2) * p - b * x * y)
    eq(
        E.subs(z, 0),
        a
        * (
            y * y
            - 2 * (2 * a * a - 3 * a + 2) * y
            + b * (1 - 5 * a + 4 * a * a - 2 * a**3)
        ),
    )
    eq(E.diff(z), -(3 * a * a - 4 * a + 2) + 2 * y)
    positive((-E.subs({z: 0, y: S.Rational(1, 3)})).subs(a, a / 4), (a,))
    positive((-E.subs(z, a / 2)).subs({a: a / 4, y: y / 3}), (a, y))

    k = S.cancel(E / d)
    h = S.cancel(s - k)
    m = S.cancel(1 - x * k - y * h - z * w)
    H = S.cancel((1 - a * m - z * k - h * w) / d)
    n = S.cancel(1 - a * m - z * k - h * w)
    polys = [
        w - z,
        h - S.Rational(3, 5),
        2 * x - a * a - 1,
        x - y - a,
        S.Rational(1, 2) - w - z,
        m,
        b * m + h * w + z * k - 1,
        H,
        1 - x * (m - H) - y * H - h * k,
        1 - x * (1 - a * m - z * k) - w * (m - x * h),
        1 - b * (1 - a * n - x * m - h * k) - x * n - z * m,
    ]
    odd = S.cancel(b * n + x * m + h * k - 1).subs({y: 0, z: 0})
    positive((odd * d**2).subs(a, a / 4), (a,))

    # a is irrational, y is zero or irrational, z may equal zero.
    positive((-E).subs(z, a * z / 2).subs({a: (a + 1) / 8, y: (y + 1) / 6}), (a, y, z))
    for f in polys:
        numerator, denominator = S.cancel(f).as_numer_denom()
        # The only possible denominator, apart from a rational scalar, is d.
        assert S.cancel(denominator / (1 - 2 * a) ** S.degree(denominator, a)).is_number
        numerator *= S.sign(denominator.subs(a, 0))
        g = numerator.subs(z, a * z / 2)
        positive(g.subs({a: a / 8, y: y / 3}), (a, y, z))
        positive(g.subs({a: (a + 1) / 8, y: y / 6}), (a, y, z))
    T = S.Poly(1 - 5 * a + 4 * a**2 - 2 * a**3, a)
    assert T.is_irreducible and abs(T.LC()) > 1
    print("Low-side contribution bounds and exclusions through nine checked.")


def powers():
    p, q, w, c = S.symbols("p q w c")
    e = S.symbols("e:5")
    g = S.symbols("g:10")
    unit = [1, 0, p, q, w, 0, c]
    # Out[i,j] = [x^(j-i)] Gamma/U^i.
    out = {}
    v = [S.S(1)] + list(g[1:])
    for i in range(5):
        for j in range(10):
            out[i, j] = v[j - i] if i <= j else S.S(0)
        for j in range(10):
            v[j] -= sum(unit[a] * v[j - a] for a in range(1, min(j + 1, len(unit))))
            v[j] = S.expand(v[j])

    def coeff(j, h):
        return out[0, j] + sum(e[i] * out[i, j] for i in range(1, h + 1))

    for j, v in [
        (1, g[4] - p * g[2] - q * g[1] + p * p - w),
        (2, g[3] - 2 * p * g[1] - 2 * q),
        (3, g[2] - 3 * p),
        (4, g[1]),
    ]:
        eq(out[j, 5], v)

    qsubs = {p: 0, w: 0, g[3]: 2 * q, g[4]: q * g[1], g[5]: 0}
    eq(out[2, 8].subs(qsubs), g[6] - q * q - 2 * c)
    qsubs[g[6]] = q * q + 2 * c
    for h in (2, 3, 4):
        if h >= 3:
            qsubs[g[2]] = 0
        eq((coeff(6, h) + q * coeff(3, h)).subs(qsubs), 3 * q * q + 2 * c)

    psubs = {q: 0, w: 0, g[2]: 3 * p, g[3]: 2 * p * g[1], g[4]: 2 * p * p, g[5]: 0}
    eq(out[3, 9].subs(psubs), g[6] + 2 * p**3 - 3 * c)
    psubs[g[6]] = 3 * c - 2 * p**3
    eq(out[2, 9].subs(psubs), g[7] - 2 * g[1] * (c - p**3))
    psubs[g[7]] = 2 * g[1] * (c - p**3)
    eq(out[1, 9].subs(psubs), g[8] + 2 * p**4 - 4 * c * p)
    psubs[g[8]] = 2 * p * (2 * c - p**3)
    for h in (3, 4):
        if h == 4:
            psubs.update({g[1]: 0, g[3]: 0, g[7]: 0})
        eq((coeff(6, h) + p * coeff(4, h)).subs(psubs), 3 * c)
        eq((coeff(8, h) - (c - p**3) * coeff(2, h)).subs(psubs), c * p + p**4)
    print("Equal-parameter packet calculations checked.")


def different():
    p, q, w, z, c, d, X, Y = S.symbols("p q w z c d X Y")
    # (p,w,c),(q,z,d) are even packets. X,Y are gamma_1,gamma_2.
    G = [S.S(1), X, Y, (p + q) * X, p * (Y - p) + w, 0, S.Symbol("g6"), 0]

    def divide(V, u, v, l):
        r = V[:]
        for i in range(len(r)):
            if i >= 2:
                r[i] -= u * r[i - 2]
            if i >= 4:
                r[i] -= v * r[i - 4]
            if i >= 6:
                r[i] -= l * r[i - 6]
        return r

    one = divide(G, p, w, c)
    both = divide(one, q, z, d)
    eq(one[6], G[6] - c - (Y - p) * w)
    eq(both[5], -X * (p * q + w + z))
    eq(both[7], X * (p * q * (p + q) + p * w + q * z - c - d))
    eq(both[7].subs({q: p, z: w, d: c}), 2 * X * (p**3 + p * w - c))

    u, l, f = S.symbols("u l f")
    g4 = p * (Y - p) + w
    start = [
        S.S(1),
        X,
        p + q + u,
        (p + q) * X,
        g4.subs(Y, p + q + u),
        0,
        c + (q + u) * w,
        0,
    ]
    triple = divide(divide(divide(start, p, w, c), q, z, d), u, l, f)
    eq(triple[4], -(q * u + z + l))
    # In the three-packet case, the product U1 U2 U3 agrees with Gamma at
    # even coefficients 0, 2, 4 and, when 9 is a hole, 6.
    eq(
        triple[6] + (p + q + u) * triple[4],
        start[6] - (c + d + f + w * (q + u) + z * (p + u) + l * (p + q) + p * q * u),
    )
    print("Unequal-parameter packet calculations checked.")


def mixed():
    # A single even packet per side, and a contribution O(X), O(-X).
    L, M, J, K, u, V, r, p, w, xi = S.symbols("L M J K u V r p w xi")
    eta = 1 - L - xi
    G = [1, u, V, r, p * (V - p) + w]
    R = [1, L, M, J, K]
    Q = [sum(G[i] * (-1) ** i * R[n - i] for i in range(n + 1)) for n in range(5)]

    def actual(F, t):
        return [
            1,
            F[1] + t,
            F[2] + t * F[1],
            F[3] + t * (F[2] - p),
            F[4] + t * (F[3] - p * F[1]),
        ]

    A = actual(G, xi)
    B = actual(Q, eta)
    eq(A[1] + B[1], 1)
    eq(A[2] - B[2], u - M - L * eta)
    eq((Q[4] - p * (Q[2] - p) - w).subs(L, 0), M * V - J * u + K - p * M)
    z = S.symbols("z")
    d = S.sqrt(5)
    sub = {L: 0, M: 0, J: 0, K: 0, xi: (1 - d) / 2}
    eq((A[2] + B[2] - 1 + A[1] * B[1]).subs(sub), 2 * V - u**2 - 2)
    eq((A[3] + B[3]).subs(sub), V - p)
    sub.update({p: 1, V: 1 + u * u / 2})
    eq(
        (A[4] + B[4]).subs(r, z - xi * u * u / 2).subs(sub),
        2 * w + d * (u - z) + (d - 1) * u * u / 4,
    )
    assert d * ((d - 1) / 2 - S.Rational(1, 8)) > 1
    assert d + (d - 1) / 4 < S.Rational(51, 20)
    print("Mixed odd and pure packet calculations checked.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    low()
    powers()
    different()
    mixed()
