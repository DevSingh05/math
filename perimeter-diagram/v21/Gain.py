"""Uniform lower bound for the excess over the full model.

Run with Curve.py and python-flint 0.9.0, assertions enabled.
"""

import Curve
from flint import arb as A, arb_series as J, ctx

ctx.prec = 112
ctx.cap = 4
pi = A.pi()


def full(e, p):
    x = e * e
    i = x.asin()
    z = (pi - p) / 2
    L = p + z - 2 * i
    a = (p + z - i).sin() * (L.cos() + (p - z).cos())
    D = (L.sin() ** 2 + 2 * x * a).sqrt()
    y = a / (D * (D + L.sin()))
    k = 1 - 2 * x * y
    gz = (
        4
        * x
        * y
        * (1 - x * y)
        * z.sin()
        / ((1 - (k * z.sin()) ** 2).sqrt() + k * z.cos())
    ).asin()
    P = (2 * i + gz) / x
    return y, P


def sym(e, y):
    x = e * e
    k = 1 - 2 * x * y
    B = 1 / (2 * x)
    tau = 2 * (e * ((1 - 2 * y) / (2 * k)).sqrt()).asin()

    def g(v):
        return (
            4
            * x
            * y
            * (1 - x * y)
            * v.sin()
            / ((1 - (k * v.sin()) ** 2).sqrt() + k * v.cos())
        ).asin()

    z = (pi / 2 + tau) / 2
    b = g(z) - tau
    cd = 2 * (-(b / 2).sin() * (1 - x).sqrt() / e).asin()
    d = (-b.sin() / (1 - 2 * x + 2 * (b / 2).sin() ** 2)).atan() + (
        2 * x * cd.sin() / (1 - 2 * x * cd.cos())
    ).atan()
    c = d + cd
    m = (x * c.sin() / ((d - b) / 2).cos()).asin() / x
    chi = (B * g(z).sin()).asin()
    return 2 * (m + B * g(z) + pi / 2 - chi - c)


def drv(e, p):
    y, P = full(e, J([p, 1]))
    L = sym(e, J([y[0], 1]))
    a = P[1] / y[1]
    b = (P[2] - a * y[2]) / y[1] ** 2
    c = (P[3] - a * y[3] - 2 * b * y[1] * y[2]) / y[1] ** 3
    return y[0], y[1], 2 * b, L[1] - a, 6 * (L[3] - c)


def start(e):
    x = e**2
    i = x.asin()
    return (1 - x).asin() + 2 * i - (2 * x * ((1 - x).asin() + i).cos()).asin()


def cover(e, p, d=0):
    if d >= 12:
        y, yp, Fyy, _, Hyyy = drv(e, p)
        if yp < -A(".30") and 0 < y < A(".28") and Fyy < 70 and Hyyy < 0:
            return (1, d)
    assert d < 25, (d, e, p)
    if e.rad() * 8 > p.rad():
        m = e.mid()
        l = cover(e.lower().union(m), p, d + 1)
        r = cover(m.union(e.upper()), p, d + 1)
    else:
        m = p.mid()
        l = cover(e, p.lower().union(m), d + 1)
        r = cover(e, m.union(p.upper()), d + 1)
    return (l[0] + r[0], max(l[1], r[1]))


def slope(e):
    x = e * e
    i = x.asin()
    a = start(e)
    k = (1 - x) / a.sin()
    z = (pi - a) / 2
    beta = (1 - x).asin()
    D = pi / 2 - i

    def cosG(v):
        return (1 - (k * v.sin()) ** 2).sqrt()

    def K(v):
        return 1 - k * v.cos() / cosG(v)

    h = K(z) / K(a)
    psi = (1 - h) / (1 - h / 2) - i.cos() * ((D - beta).tan() + (beta - D / 2).tan())
    return 2 * psi * ((1 - K(z) / 2) * a.tan() / k + z.sin() / cosG(z))


def ends():
    ctx.cap = 2
    for j in range(1024):
        e = A(".0837") + A(".0514") * (j + A(".5 +/- .5")) / 1024
        assert slope(J([e, 1]))[1] < 0
        a = start(J([e, 1]))
        radius = 1 / (2 * a.sin())
        assert -radius[1] * (1 - e * e) ** 2 / e < -A(".55")
    t = A(".490707758897721815419979 +/- 1.01e-24")
    e = ((1 - 2 * t) / (2 - 2 * t)).sqrt()
    assert A("1.398436030835581046") < slope(e) < A("1.398436030835581047")
    t = A(".496471981302756540772351 +/- 1.01e-24")
    e = ((1 - 2 * t) / (2 - 2 * t)).sqrt()
    R = A(".501727096442198723785905 +/- 1.01e-24")
    gap = 1 / (2 * start(e).sin()) - R
    assert A(".00109466890523973640004") < gap < A(".00109466890523973640006")
    print("Coefficient and minimum width verified")


def H(e, p):
    y, P = full(e, p)
    return sym(e, y) - P


def check(e, y, p, q, trend):
    ctx.cap = 4
    p0 = start(e)
    assert A("1.185") < p < p0 < A("1.466")
    y0 = full(e, p0)[0]
    assert y - y0 > A(".1")
    c = drv(e, p0)[3]
    assert A("1.35") < c < A("1.75"), (e, c)
    assert -trend > c + A(".3"), (e, c, trend)
    he = H(J([e, 1]), p)[1]
    hp = H(e, J([p, 1]))[1]
    v = H(e.mid(), p.mid()) + he * (e - e.mid()) + hp * (p - p.mid())
    hy = drv(e, p)[3]
    d = A(".006")
    assert v - d * (hy + c) > A(".0018"), (e, c, v, hy, v - d * (hy + c))
    for j in range(4):
        a = y - A(".0015") * (j + A(".5 +/- .5"))
        assert 0 < a < A(".26")
        Curve.geom(e, a, p, q, "strip")
        z = J([a, 1])
        T = Curve.geom(e, z, p, q)
        assert T[3][1] < 0
        assert T[5][2] > -15 and sym(e, z)[2] > -15
    ctx.cap = 2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print(
        "Third derivative, leaves and maximum depth",
        cover(A(".0837").union(A(".1351")), A("1.185").union(A("1.466"))),
    )
    ends()
    Curve.test(4096, check)
