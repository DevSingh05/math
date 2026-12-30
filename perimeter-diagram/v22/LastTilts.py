"""Larger tilts via the moving comparison on the diameter chord.

Requires python-flint 0.9.0 and assertions, beside CapLast.py and AlignedSix.py.
"""

from CapLast import A, J, I, ctx, pi, Cap, asinc, mapbox, outside, run


def move(z, mode):
    e, x, t, b = z.e, z.x, z.t, z.b
    e3 = e * x
    p = t.p
    N = t.N
    D = t.D
    T = z.Ya
    Z = b.p
    j = z.j
    d = z.d0
    h = 2 * A("1.1")
    a = e * h
    ca = a.cos()
    sa = a.sin()
    ch = (a / 2).cos()
    # cos delta denominator
    B0 = t.cc * t.h + t.sc * t.l
    X = t.sh / (((1 + e * B0) / 2).sqrt() * ((1 + e * D) / 2).sqrt()) + d * z.ci / N
    S = z.Y + z.k * e3 * (t.u / z.fh) ** 2
    H = z.Y + z.k * e * z.h * z.h
    sg = z.sg
    cg = z.cg
    u0 = z.u0
    if mode == "cost":
        xi0 = X - 2 * sg * (cg + x * D * sg / N)
        slope = (
            z.k * sg * (u0 * t.cf - t.u * cg)
            - 3 * H * sg * cg / N
            + (1 - e * S) * (-3 * sg * sg + 3 * sg * cg * D / N)
            + xi0 * S * T
        )
        cs = t.cf * cg + 4 * e**6 * u0 * t.u
        sup = z.Y + z.k * e3 * (t.u * cg - u0 * t.cf) ** 2 * 2 / (1 + cs)
        jump = (
            4
            * u0
            * (
                asinc(e * sg) * (1 - e * sup)
                - (1 - e * S) * (cg + x * D * sg / N)
                + x * H * sg / N
            )
        )
        return X, slope, jump
    if mode == "third":
        ep = t.u * cg / z.fh - 2 * u0 * z.fh
        E = z.Y + z.k * e3 * ep**2

        def angle(r):
            g = (r / 2).tan()
            v = r + e * z.gam
            m = 2 * (e * sg + g * cg)
            sin = N * v.cos() + e * D * v.sin()
            cos = e * D * v.cos() - N * v.sin()
            xi = e * X - m * sin / N
            U = (
                -2 * r
                + (2 + e * E + e * S) * g
                - e * H * m * v.sin() / N
                + xi * (e * S * (1 + T * g) / (1 - T * g) - 1)
            )
            return cg * (1 + g * g) * sin + m * cos, U

        return angle

    # displaced radii
    Cs = e * (b.cc * b.h + b.sc * b.l)
    Ss = b.sc * b.h - x * b.cc * b.l
    g = sinc(a / 2) * h / (2 * ch)
    D1 = D * ca - N * h * sinc(a)
    N1 = N * ca + e * D * sa
    t1 = (p + e * g) / (1 - e * g * p)
    T1 = (T + e * g) / (1 - e * g * T)
    Z1 = (Z - e * g) / (1 + e * g * Z)
    d1 = (
        2
        * ((1 - (Cs * ca + Ss * sa)) / 2).sqrt()
        * b.sh
        / (((1 + e * b.D * ca + b.N * sa) / 2).sqrt() * z.ci)
    )
    j1 = t1 - e * d1 * z.ci / N1
    if mode == "stable":
        rm = t.sc / t.cosh
        rp = b.sc / b.cosh
        cm = (1 - x * x * rm * rm).sqrt()
        cp = (1 - x * x * rp * rp).sqrt()
        Ab = (t.dh + 3 * z.st * asinc(e * z.st) - z.f) / 2 + t.M - h
        U = z.st * cm - e * rm * z.ct
        W = (1 - x * U * U).sqrt()
        T = z.st * (
            e**3 * (rp**2 - rm**2) / (cm + cp)
            + 4 * e**5 * cp * b.u**2 / (1 + b.cf)
            - 2 * e**4 * rp * b.u
        )
        T += z.ct * (-rm - rp * b.cf + cp * 2 * e * b.u)
        P = Z1 * b.cosh + e * b.sh
        dZ = -b.D * (1 + e * b.D / (1 + b.N)) / (1 + e * b.D) - g * (1 + Z * Z1)
        dP = dZ * b.cosh - e * b.sh**2 / (1 + b.cosh) + b.sh
        dB = -e * U**2 / (1 + W) + Ab * sinc(e * Ab)
        return T - e * U * D1**2 / (1 + N1) - b.sh * (dP + P * dB)
    X1 = (
        t.sh
        / (
            ((1 + e * B0 * ca - (t.sc * t.h - x * t.cc * t.l) * sa) / 2).sqrt()
            * ((1 + e * D1) / 2).sqrt()
        )
        + d1 * z.ci / N1
    )
    # normalized difference
    shift = g * (1 + Z * Z1)
    ZZ = -b.D * (1 + e * b.D / (1 + b.N)) / (1 + e * b.D)
    pp = -D * (1 + e * D / (1 + N)) / (1 + e * D)
    a0 = ZZ - pp
    a1 = a0 - shift - g * (1 + p * t1)
    sum0 = g * (a0 * Z1 + p * a1)
    corr = e * (
        d * (x - D * D) / (N * (N + z.ci)) - d1 * (x - D1 * D1) / (N1 * (N1 + z.ci))
    )
    ca0 = (
        -x * (d - d1)
        + h * sinc(a / 2) * (Cs * ch + Ss * (a / 2).sin())
        - shift * Cs
        + Z1 * h * sinc(a / 2) * (Ss * ch - Cs * (a / 2).sin())
    )
    ch0 = (
        -x * (d - d1)
        - h * sinc(a / 2) * (e * D * ch - N * (a / 2).sin())
        - j * D
        + j1 * D1
    )
    Tdiff = -g * (1 + T * T1)
    theta = (j + e * g) / (1 - j * e * g)
    mult = (1 - T1 * theta) / (1 + T1 * theta)
    C = z.Y + z.k * e * z.h1 * z.h1
    A1 = z.Y + z.k * e3 * (b.u / z.fh1) ** 2
    total = sum0 + corr + ca0 * A1 + ch0 * H + shift * C + (Tdiff + X - X1 * mult) * S
    return X, j1, X1, total


def sinc(t):
    c = t[0] if isinstance(t, J) else t
    if abs(c) > A(".02"):
        return t.sin() / t
    if isinstance(t, A):
        return 1 + A(0, abs(t) ** 2 / 6)
    h = A(0, abs(c) ** 2 / 6)
    return J(
        [1 + h, A(0, abs(c * t[1]) / 3), A(0, (abs(c * t[2]) + t[1] * t[1] / 2) / 3)]
    )


def larger(e, v, w):
    e, y, q = mapbox(e, v, w)
    if outside(e, y):
        return "out"
    if q > A("4.8"):
        return "out"
    z = Cap(e, y, q).five(False)
    if z.S < 0 or z.de < 0 or z.F > 0 or (z.S > 0 and z.F < 0):
        return "off"
    z = z.five()
    if not z.j > 0 or not z.t.M - z.K > A("2.2"):
        return 1
    if not z.de > 0 or not e * z.delta < A(".5"):
        return 2
    X, slope, jump = move(z, "cost")
    if not X > 0 or not slope > 0:
        return 3
    if not z.de * slope / 2 + z.de**3 / 12 > jump:
        return 4
    X, j, X1, total = move(z, "value")
    if not j > 0 or not X1 > 0:
        return 5
    if not total > 0:
        return 6
    if not move(z, "stable") > 0:
        return 7
    fn = move(z, "third")
    for i in range(4):
        g, c = fn(J([e * z.de * (i + A(".5 +/- .5")) / 4, 1]))
        if not g[0] > 0 or not 6 * c[3] < -1:
            return 9
    return "ok"


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    ctx.cap = 4
    run(larger)
