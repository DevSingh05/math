"""Strict comparison from the four-arc merger to the vanishing cut.

Use python-flint 0.9.0 with assertions enabled. Place CutChoice.py and
Curve.py in this directory.
"""

from CutChoice import Model, A, J, ctx, pi, hull, rec

ctx.prec = 112
ctx.cap = 3


def shifts(z):
    H = pi / 2 - z.d
    M = pi / 2 - z.c
    omega = z.q + z.f - z.gamma
    delta = z.de + z.gamma
    d0, j, V = z.dual()
    TY = ((z.c - z.b) / 2).tan()
    rho = 2 * z.gamma.cos()
    z1 = (j - TY) * (H - M).sin() / (rho * (H - omega).sin())
    z2 = -V / (rho * delta.sin())
    T = (z.de / 2).tan()
    return T, z1, z2, j, rho * (H - omega).sin() / (H - M).sin()


def cost(T, z):
    B = 2 / (1 + T * (T - z))
    return B * B * (T - B * z / 6)


def signs(e, y, q):
    z = Model(e, y, q).five()
    if z.s < 0 or z.de < 0:
        return 1
    if not A(".05") < q:
        return 2
    K = z.a - z.i
    H = pi / 2 - z.d
    M = pi / 2 - z.c
    D = pi / 2 - z.b
    J0 = z.l - pi / 2
    C = z.h - pi / 2
    A0 = z.a - pi / 2
    omega = q + z.f - z.gamma
    delta = z.de + z.gamma
    if not (-pi < A0 < C < J0 < K < 0 < M < H < D < pi + C and H < pi + A0):
        return 3
    if not (delta < A(".5") and M - omega < A(".5") and 0 < H - omega < pi):
        return 4
    if not (H - K < pi and D - omega - z.gamma < pi and omega - z.gamma - A0 < pi):
        return 5
    v = Model(e, y, J([q, 1])).five()
    d0, jj, mar = v.dual()
    TY = ((v.c - v.b) / 2).tan()
    if not d0[0] > 0 or not jj[0] > 0:
        return 6
    if not mar[0] > 0 and not mar[1] > 0:
        return 8
    if not jj[0] < TY[0] and not jj[1] < TY[1]:
        return 9
    if z.F < 0:
        return 1
    if not z.de > 0:
        return 10
    T, z1, z2, j, b = shifts(z)
    if not z.dual()[0] > 0 or not j > 0 or not b > 0:
        return 6
    for w in (z1, z2):
        if not w < T or not b * w < j:
            return 7
    return 1


def comparison(e, y, q):
    z = Model(e, y, q).five()
    if z.s < 0 or z.de < 0 or z.F < 0:
        return 1
    if not z.de > 0 or not q < A(".30"):
        return 2
    z = Model(e, y, J([q, 1])).five()
    T, z1, z2, _, _ = shifts(z)
    F = z.F
    N = J([-F[1], -2 * F[2]])
    if not N[0] > A(".2"):
        return 3
    if z1[0] < 0 and z2[0] < 0:
        return 1
    V = 1 / (2 * N) + A(".3") * F / N / N / N
    for n, w in enumerate([z1, z2]):
        if w[0] < 0:
            continue
        if not w[0] < T[0]:
            return 4
        U = cost(T, w)
        if not U[0] > 0 or not V[0] > 0:
            return 5
        g = w - F * (A(".97") * V / U).sqrt()
        if not g[0] < 0:
            if n == 0 and not g[1] > 0:
                return 6
            if n == 1 and not g[1] < 0:
                return 7
    return 1


def domain():
    return [hull(".0837", ".1351"), hull(".19", ".25524"), hull(0, ".52")]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print("Dual signs", rec(domain(), signs, [3, 3, 1]), flush=True)
    print("Derivative comparison", rec(domain(), comparison, [3, 3, 1]), flush=True)
