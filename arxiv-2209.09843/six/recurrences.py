"""Check the exchange multipliers in Six23.md by direct truncated division."""

import sympy as s

a, al, u, v, c, l, q, w, A, B, U, V, R, Z, x, y, e = s.symbols(
    "a al u v c l q w A B U V R Z x y e"
)
b = 1 - a
be = 1 - al
T = 1 - al * be
t = 1 - a * b
AA = [1, 0, a, 0, U, A, R, 1 - Z, 0, a + (b - a) * Z]
BB = [1, 0, b, 0, V, B, 0, Z, 0, 0]
XX = [1, 0, 0, al, 0, x, T, 0, 0, 0]
YY = [1, 0, 0, be, e, y, 0, 0, 0, 0]


def eq(x, y):
    assert s.cancel(x - y) == 0, (s.factor(x - y), s.factor(x), s.factor(y))


def divide(P, R):
    out = []
    for i, k in enumerate(P):
        out.append(
            s.expand(k - sum(R[j] * out[i - j] for j in range(1, min(i + 1, len(R)))))
        )
    return out


def exc(S, R, m):
    P = divide(S, R)
    return P, [P[0]] + [s.expand(P[j] + m * P[j - 1]) for j in range(1, len(P))]


def bot(C, r):
    return exc(C, [1, l, r, l * r + q, w, c / l, c], l)


def top(C, r):
    return exc(C, [1, 1 / l, w / c, (l * r + q) / c, r / c, l / c, 1 / c], 1 / l)


def check():
    for L, H, d in ((AA, XX, u), (BB, YY, v)):
        P, K = bot(L, d)
        M, F = top(H, d)
        eq(K[3], -q)
        eq(F[2], -w / c)
        eq(F[5].subs({w: 0, x: 0, y: 0}), -q / (c * l**2) - l / c)
        eq(K[5].subs({q: 0, A: 0, B: 0}), l * w - c / l)
        eq(F[4].subs({q: 0, e: 0}), -w / c * (1 / l**2 - w / c))
        for j in range(10):
            p = lambda h: P[h] if h >= 0 else 0
            k = lambda h: K[h] if h >= 0 else 0
            m = lambda h: M[h] if h >= 0 else 0
            f = lambda h: F[h] if h >= 0 else 0
            eq(
                K[j],
                L[j] - d * k(j - 2) - q * p(j - 3) - w * p(j - 4) - c / l * k(j - 5),
            )
            eq(
                F[j],
                H[j]
                - w / c * m(j - 2)
                - l * d / c * f(j - 3)
                - q / c * m(j - 3)
                - l / c * f(j - 5),
            )
    P, K = bot(AA, u)
    Q, L = bot(BB, v)
    M, F = top(XX, u)
    N, J = top(YY, v)
    # Type I
    I = {q: -(l**3), w: 0, x: 0, y: 0}
    eq(F[4].subs(I), -l * l / c)
    eq(J[4].subs(I), e - l * l / c)
    eq(L[4].subs(I), V - v * (b - v) - l**4)
    eq(J[3].subs(I).subs(c, l * l), be - v / l + l)
    eq(J[6].subs(I).subs(c, l * l).subs(v, l * l + be * l), -1 / l**2)
    be1 = u / l - l
    eq(F[6].subs(I).subs(c, l * l), T - be1 * (al - be1) - 1 / l**2)
    eq(1 - b * (1 - a * B - b * (1 - B)) - t * (1 - B), a * (1 + b) * B)
    # Type II identities
    II = {q: 0, w: c / l**2, A: 0, B: 0}
    eq(J[3].subs(II), be - l * v / c + 1 / l**3)
    eq(L[4].subs(II), V - v * (b - v) - c / l**2)
    eq(F[6].subs(II), T - (l * u / c - 1 / l**3) * (al - (l * u / c - 1 / l**3)))
    eq(J[6].subs(II).subs(v, (be + 1 / l**3) * c / l), -e / l**2)
    eq(K[7].subs(II), 1 - Z + c * l)
    eq(L[7].subs(II), Z + c * l)
    for poly, expect in [(L[6], -c / l**2 * Q[2]), (L[9], c * l * Q[2])]:
        eq((poly - expect).subs(II).subs(V, v * (b - v) + c / l**2).subs(c, -Z / l), 0)
    eq((K[6] - (R - u * K[4] - c / l**2 * P[2])).subs(II), 0)
    eq((K[9] - (1 + l**2 - 2 * P[2])).subs(II).subs({Z: 1, c: -1 / l}), 0)
    eq(1 - al * (1 - be * x - al * (1 - x)) - T * (1 - x), be * x * (1 + al))
    eq(
        (1 - l * s.Symbol("t"))
        * (
            1
            + l * s.Symbol("t")
            + v * s.Symbol("t") ** 2
            + l * v * s.Symbol("t") ** 3
            + c / l**2 * s.Symbol("t") ** 4
            + c / l * s.Symbol("t") ** 5
            + c * s.Symbol("t") ** 6
        ),
        1
        + (v - l * l) * s.Symbol("t") ** 2
        + (c / l**2 - l * l * v) * s.Symbol("t") ** 4
        - c * l * s.Symbol("t") ** 7,
    )
    eq(F[5].subs(II).subs(c, -1 / l), x - 2 * u + l**2 - al / l**2 - 1 / l**5)
    eq(
        (2 * u - l**2 + al / l**2 + 1 / l**5 + 2 * b - 1).subs(u, (1 + l * l) / 2 - b),
        al / l**2 + 1 / l**5,
    )
    # Degree five identities for type II
    P = divide(AA, [1, 0, u, 0, 0, c])
    Q = divide(BB, [1, 0, v, 0, 0, c])
    M = divide(XX, [1, 0, 0, u / c, 0, 1 / c])
    N = divide(YY, [1, 0, 0, v / c, 0, 1 / c])
    eq(M[6], T - u / c * (al - u / c))
    eq(N[3], be - v / c)
    eq(Q[7].subs(B, 0), Z + c * (2 * v - b))
    eq(M[5], x - 1 / c)
    eq(P[6], R - u * (U - u * (a - u)))
    eq(P[9].subs(A, 0), AA[9] - u * (1 - Z + c * (2 * u - a)) - c * (U - u * (a - u)))
    eq(
        (t - v * (b - v) - AA[9] / c).subs(Z, c * (b - 2 * v)),
        a * (1 - 1 / c) + a * (b - 2 * v) + b * v + v**2,
    )
    print("Checked all degree-five and degree-six exchange multiplier identities.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions")
    check()
