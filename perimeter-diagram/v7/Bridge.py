"""Independent exact circle projection expansion at the eight window.

Formal order-four expressions over Q[k,z,d,h] in powers of e.
Each iteration in graph() and arcs() gains an order since the
right-hand side has derivative divisible by e in its dependent variables.
Here h means sigma and d means rho.
"""

import sympy as sp

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

K, Z, d, H, e = sp.symbols("K z d h e")
R = sp.Rational
N = 6


class Jet:
    def __init__(self, *a):
        self.a = tuple(sp.expand(c) for c in a[: N + 1]) + (sp.Integer(0),) * (
            N + 1 - len(a)
        )

    def __add__(self, x):
        b = jet(x).a
        return Jet(*(u + v for u, v in zip(self.a, b)))

    __radd__ = __add__

    def __mul__(self, x):
        b = jet(x).a
        return Jet(
            *(sum(self.a[i] * b[k - i] for i in range(k + 1)) for k in range(N + 1))
        )

    __rmul__ = __mul__

    def __neg__(self):
        return Jet(*(-u for u in self.a))

    def __sub__(self, x):
        return self + -jet(x)

    def __rsub__(self, x):
        return jet(x) + -self

    def __pow__(self, n):
        if n == 0:
            return Jet(1)
        y = self ** (n // 2)
        return y * y * (self if n % 2 else 1)

    def divide_by_e(self):
        assert self.a[0] == 0
        return Jet(*self.a[1:])

    def poly(self, n=4):
        return sp.expand(sum(a * e**j for j, a in enumerate(self.a[: n + 1])))

    def check(self, p, n=4):
        err = sp.expand(self.poly(n) - p)
        assert err == 0, err


def jet(x):
    return x if isinstance(x, Jet) else Jet(x)


def root(x):
    assert x.a[0] == 1
    return sum((x - 1) ** j * sp.binomial(R(1, 2), j) for j in range(N + 1))


def sin(x):
    assert x.a[0] == 0
    return x - x**3 * R(1, 6) + x**5 * R(1, 120)


def cos(x):
    assert x.a[0] == 0
    return 1 - x**2 * R(1, 2) + x**4 * R(1, 24) - x**6 * R(1, 720)


def asin(x):
    assert x.a[0] == 0
    return x + x**3 * R(1, 6) + x**5 * R(3, 40)


def B(x):
    return x.divide_by_e().divide_by_e() * R(1, 4) + x * R(1, 2)


E = Jet(0, 1)
r = E * K
eta = 4 * E**2 * (1 - 2 * E**2 + 4 * E**4)
a = 1 - 2 * r
cinv = 1 + 2 * E**2 * a
co = sum((-2 * E**2 * a) ** j for j in range(4))
si = 2 * E * root(a * (1 + E**2 * a)) * co
vinv = eta * (1 + eta * r)
si.check(2 * e - 2 * K * e**2 - (K * K + 3) * e**3, 3)


def graph(u):
    g = E * 0
    for _ in range(4):
        g = (r + u * si - (u * u + g * g - r * r) * vinv * R(1, 2)) * cinv
    return g


def arcs(p, z, D):
    sk = sl = sj = sm = E * 0
    for _ in range(4):
        A = p + root(1 - sk**2)
        Y = p + root(1 - sl**2)
        U = Y - root(1 - sm**2)
        Bm = A - root(1 - sj**2)
        GA, GY = graph(A), graph(Y)
        sk = E * z - GA
        sl = E * z + GY
        sj = -GA - graph(Bm)
        sm = GY + graph(U)

    def right(u):
        return asin(eta * u - (1 - eta * r) * si)

    part = right(A) - right(U) + right(Y) - right(Bm)
    return B(part) + (asin(sm) - asin(sj)) + 2 * B(asin(eta * sin(E * D))) - 2 * E * D


def chord_x():
    t = E * H
    tc = cos(asin(eta * sin(E * d))) - eta * cos(E * d)
    ys = eta * E * Z - (1 - r * eta) * sin(t)
    xp = B(root(tc**2 - ys**2) - (1 - r * eta) * cos(t))
    xp.check(
        -1 + K * e + e**2 * (d * d / 2 + H * Z - H**2 / 2) + K * H**2 * e**3 / 2, 3
    )
    return xp


if __name__ == "__main__":
    p = chord_x()
    full = arcs(p, Z, d)
    origin = arcs(r - 1, 0, 0)
    print("base", origin.poly())
    J = lambda x: 4 * x**2 - x**3 / 3
    f = (
        J(d)
        - 4 * (Z - H) ** 2
        + e * (12 * (1 - K) * (d**2 - (Z - H) ** 2) + 4 * K * H**2)
    )
    (full - origin).check(e**3 * f)
    print("independent total length expansion verified")
    s, t = sp.symbols("s t")
    u = (s + t) / 2
    v = (s - t) / 2
    F = (
        J(K - u)
        - 4 * v**2
        + e
        * (
            2 * K * (8 * (K - u) - (K - u) ** 2)
            + 12 * (1 - K) * ((K - u) ** 2 - v**2)
            + 4 * K * (K - 2 + v) ** 2
        )
    )
    H0 = sp.hessian(F, (s, t)).subs({K: 8, s: 0, t: 0, e: 0})
    assert H0 == -4 * sp.eye(2)
    for i, q in enumerate((s, t)):
        g = F.diff(q).subs({s: 0, t: 0})
        assert g.subs({K: 8, e: 0}) == 0
        assert g.diff(K).subs({K: 8, e: 0}) == 4
        assert g.diff(e).subs(K, 8) == 4 * (232 - 96 * i)
    print("slack derivatives verified")
