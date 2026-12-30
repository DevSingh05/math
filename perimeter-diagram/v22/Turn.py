"""Local exclusion at the opening of the second unit arc on the right.

Use python-flint 0.9.0 with assertions enabled. The signed perimeter
depends on the largest half-gap u, the tilt q and auxiliary tilt Q.
"""

from flint import arb, ctx

ctx.prec = 144
pi = arb.pi()
I = arb


def pair(lo, hi):
    return I(lo).union(I(hi))


t = pair(".496471981302756540772351", ".496471981302756540772352")
R = pair(".501727096442198723785905", ".501727096442198723785906")
q0 = pair(".273219485853927793514752", ".273219485853927793514753")
s = 1 - t
B = s / (1 - 2 * t)
k = R / s
T = B * k
i = (1 / (2 * B)).asin()
a = (1 / (2 * R)).asin()


def bounds(u, Q, q):
    half = pi / 2
    tau = half - u
    w = (pi - u - Q) / 2
    V = (1 - (k * w.sin()) ** 2).sqrt()
    g = ((1 - k * k) * w.sin() / (V + k * w.cos())).asin()
    b = g - tau
    K1 = 1 - k * w.cos() / V
    J1 = k * (1 - k * k) * w.sin() / V**3
    e = k * u.sin()

    def side(h):
        X = -h.sin()
        Y = 2 * e - h.cos()
        C = 2 * B * e * (h.cos() - e) + 1 / (2 * B)
        S = (1 - C * C).sqrt()
        d = (X / Y).atan() + (S / (B - C)).atan()
        c = d + C.acos()
        assert X > 0 and Y > 0 and 0 < C < 1 and 0 < d < c < half
        return c, d

    cm, dm = side(b)
    alpha = 2 * i - dm
    cp, dp = side(alpha)
    A = alpha - half
    H = half - dm
    C = dp - half
    D = half - b
    J = cp - half
    K = alpha - i
    M = half - cm
    Yx = B * ((k - g.cos()) * u.cos() + u.sin() * g.sin())
    Yy = B * ((k - g.cos()) * u.sin() - u.cos() * g.sin())
    Px = Yx - cm.sin()
    Py = Yy + cm.cos()
    Ax = Px + K.cos()
    Ay = Py - K.sin()
    assert 0 < (pi - u - q) / 2 < (pi - u + q) / 2 < u
    assert 0 < w < (pi - u + Q) / 2 < u and u > pi / 3 and tau > 0
    assert -pi < A < C < J < K < 0 < M < H < D < pi + C and H < pi + A
    assert A < -half and H < half < D and half - H < I(".2") and half + C < I(".2")
    assert K - A < pi and D - M < pi and H - K < pi and J - C < pi
    assert abs(Ay) < I(".4") and abs(Yy) < I(".4")
    assert 1 - B * (1 - k) > 0
    assert all(
        x * x + y * y < (1 - B * (1 - k)) ** 2
        for x, y in ((Ax, Ay), (Px, Py), (Yx, Yy))
    )
    # The right and opposite cone coefficients of Section 38.
    tZ = ((J - C) / 2).tan()
    tY = ((D - M) / 2).tan()
    tU = ((H - M) / 2).tan()
    d = (1 - (J - A).cos() - tZ * (J - A).sin()) / (K - A).sin()
    E = tY - tU

    # Differentiated side equations, j=u or Q.
    def derivatives(eta, c, d, etaj, ju):
        dj = (2 * k * u.cos() * ju * c.cos() - (c - eta).sin() * etaj) / (c - d).sin()
        cj = (
            B
            * (2 * k * u.cos() * ju * d.cos() - (d - eta).sin() * etaj)
            / (c - d).sin()
        )
        return cj, dj

    bu = 1 - K1 / 2
    bQ = -K1 / 2
    cmu, dmu = derivatives(b, cm, dm, bu, 1)
    cmQ, dmQ = derivatives(b, cm, dm, bQ, 0)
    cpu, dpu = derivatives(alpha, cp, dp, -dmu, 1)
    cpQ, dpQ = derivatives(alpha, cp, dp, -dmQ, 0)
    dtZ = (cpQ - dpQ) * (1 + tZ * tZ) / 2
    d0Q = (
        (J - A).sin() * (cpQ + dmQ)
        - dtZ * (J - A).sin()
        - tZ * (J - A).cos() * (cpQ + dmQ)
    ) / (K - A).sin()
    EQ = ((1 + tY * tY) * (-bQ + cmQ) - (1 + tU * tU) * (-dmQ + cmQ)) / 2
    dmQQ = (
        (cmQ - bQ) * (cm - b).cos() * K1 / 2
        - (cm - b).sin() * J1 / 4
        - dmQ * (cm - dm).cos() * (cmQ - dmQ)
    ) / (cm - dm).sin()

    # Third circle, radial slacks and fixed-triple comparison.
    X = Px + T * q.cos()
    Y = -Py + T * q.sin()
    L2 = T * T + 2 * T * (Px * q.cos() - Py * q.sin()) + Px * Px + Py * Py
    L = L2.sqrt()
    hsin = (Px * q.sin() + Py * q.cos()) / L
    hcos = (1 - hsin * hsin).sqrt()
    omega = q - hsin.asin()
    delta = ((B * B - L2 - 1) / (2 * L)).acos()
    gamma = (delta.sin() / B).asin()
    c3 = ((delta - gamma) / 2).tan()
    m = 2 * (delta.sin() - c3 * delta.cos())
    xi = E + (d * (H - K).sin() - m * (H - omega).sin()) / (H - M).sin()
    margin = d * (M - K).sin() - m * (M - omega).sin()
    assert X > 0 and Y > 0
    assert omega - gamma - A < pi
    assert K < 0 < omega - delta < omega - gamma < omega + gamma < M
    assert 0 < gamma < delta < I(".4")
    assert 0 < M - omega < I(".4") and D - omega - gamma < pi
    assert d > 0 and xi < tY and margin > I(".005")
    # DQ is alpha_Q.  L is the distance from P to the third center.
    DQ = -dmQ
    LQ = B * DQ * (dm + omega).cos()
    omQ = -B * DQ * (dm + omega).sin() / L
    Lu = Px * omega.sin() + Py * omega.cos() + B * (-dmu - 1) * (dm + omega).cos()
    delL = 1 / (delta.sin() * (1 - delta.cos() / (B * gamma.cos())))
    c3L = (1 + c3 * c3) / (2 * delta.sin())
    mL = 2 * ((delta.cos() + c3 * delta.sin()) * delL - c3L * delta.cos())
    Lq = -T * hsin
    omq = T * hcos / L
    h2q = -omq - delL * Lq
    Gamma = d * (H - K).sin() + E * (H - M).sin() - m * (H - omega).sin()
    GammaQ = (
        d0Q * (H - K).sin()
        + EQ * (H - M).sin()
        + E * (H - M).cos() * (DQ + cmQ)
        - mL * LQ * (H - omega).sin()
        - m * (H - omega).cos() * (DQ - omQ)
    )
    Pu = B * (dpu + bu) - cpu - cmu - m * Lu
    PQ = B * DQ * Gamma
    Pqq = T * (mL * Lq * hsin + m * hcos * (1 - omq))
    PqQ = T * (mL * LQ * hsin - m * hcos * omQ)
    PQQ = B * (-dmQQ * Gamma + DQ * GammaQ)
    assert DQ < 0 and h2q < -I(".9")
    assert Pu > I(".15") and Pqq < -I(".14") and abs(PqQ) < I(".03") and PQQ < -I(".16")
    return PQ


def slabs(i, j, n):
    s1, s2 = I(i), I(j)
    z = [s1 + (s2 - s1) * j / n for j in range(n + 1)]
    return [a.union(b) for a, b in zip(z, z[1:])]


def check():
    assert (
        a - I(".00005") < I("1.48776")
        and q0 - I(".002") < I(".27125")
        and I(".27520") < q0 + I(".002")
    )
    n = 0
    for h in slabs("-.00005", "0", 4):
        for x in slabs("-.002", ".002", 4):
            for y in slabs("-.002", ".002", 4):
                bounds(a + h, q0 + y, q0 + x)
                n += 1
    print("Hessian, signs and geometry", n, "boxes")
    n = 0
    for h in slabs("-.00005", "0", 16):
        for x in slabs("-.002", ".002", 16):
            assert bounds(a + h, q0 + I(".002"), q0 + x) < -I(".0001")
            n += 1
    print("Upper edge derivative", n, "boxes")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()
