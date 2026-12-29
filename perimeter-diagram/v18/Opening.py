"""Certified local five-arc obstruction. Requires python-flint 0.9.0."""

from flint import arb, arb_mat, arb_series, ctx

ctx.prec = 256
ctx.cap = 3
pi = arb.pi()


def circles(t, R, p, q, check=False, shift=0):
    s = 1 - t
    B = s / (1 - 2 * t)
    k = R / s
    i = (1 / (2 * B)).asin()
    a = (1 / (2 * R)).asin() + shift
    tau = pi / 2 - a
    z = (pi - a) / 2
    T = B * k

    def L(v):
        return v - (k * v.sin()).asin()

    def side(h):
        x = -h.sin()
        y = 2 * k * a.sin() - h.cos()
        n = (x * x + y * y).sqrt()
        d = (x / y).atan() + ((n * n + 1 - 1 / (B * B)) / (2 * n)).acos()
        c = (B * (d.sin() - x)).asin()
        if check:
            assert d.cos() > y
            assert x > 0 and y > 0 and 0 < d < c < pi / 2
        return c, d

    v, w = z + q / 2, z - q / 2
    b = L(w) - tau
    cm, dm = side(b)
    alpha = 2 * i - dm
    cp, dp = side(alpha)
    px = T * tau.sin() + B * (alpha - 2 * i).sin()
    py = -T * tau.cos() + B * (alpha - 2 * i).cos()
    X = px + T * q.cos()
    Y = -py + T * q.sin()
    d = (X * X + Y * Y).sqrt()
    omega = (Y / X).atan()
    delta = ((B * B - d * d - 1) / (2 * d)).acos()
    gamma = (delta.sin() / B).asin()

    # Angle names in the clockwise convention of Section 21.
    A = alpha - pi / 2
    H = alpha + pi / 2 - 2 * i
    C = dp - pi / 2
    D = pi / 2 - b
    J = cp - pi / 2
    K = alpha - i
    M = pi / 2 - cm
    f = L(p) + L((pi - p) / 2) - 2 * i
    full = 2 * B * (2 * i + L((pi - p) / 2))
    cut = B * (2 * i + dp + b + 2 * gamma) + pi - cp - cm - 2 * delta
    gap = omega - delta - K
    if check:
        rho = (arb(3) / 4 - t).sqrt() - (1 - 2 * t) / (2 * arb(3).sqrt())
        beta = (1 / (2 * s)).asin()
        a0 = beta + 2 * i - (2 * i.sin() * (beta + i).cos()).asin()
        assert rho < R < 1 / (2 * a0.sin()) and R < s
        assert pi / 3 < p < a and 0 < w < v < a and 0 < q < arb(".16")
        assert (
            -pi < A < C < J < K < 0 < omega - gamma < omega + gamma < M < H < D < pi + C
        )
        assert H < pi / 2 < D and A < -pi / 2
        assert pi / 2 - H < arb(".2") and pi / 2 + C < arb(".2")
        assert -T * tau.cos() + B * alpha.cos() < arb(".4")
        assert T * tau.cos() - B * b.cos() > arb("-.4")
        assert 0 < gamma < delta < arb(".4")
        assert J - C < pi and omega - gamma - K < pi and D - omega - gamma < pi
        assert H - K < pi and pi + A > H and A + pi / 2 < 0
        assert 0 < M - omega < arb(".4") and delta - omega > 0
        assert X > 0 and Y > 0 and abs(alpha - 2 * i) < pi / 2
        assert abs(L(v) - tau - alpha) < arb(".001")
        assert 0 < q - (L(v) - L(w)) / 2 < arb(".2")
        # Bounds for uniqueness of the merger.
        assert B < 28 and arb(".13") < tau < arb(".14") and i < arb(".019")
        assert z < arb(".86") and k > arb(".99")
        assert pi / 6 - tau + 2 * i < arb(".44")
        V = arb("1.08")
        assert 1 - k * V.cos() / (1 - (k * V.sin()) ** 2).sqrt() < arb(".05")
        # Multipliers at the merged lower endpoint.
        tz = ((J - C) / 2).tan()
        ty = ((D - M) / 2).tan()
        t3 = ((delta - gamma) / 2).tan()
        l = (1 - (J - A).cos() - tz * (J - A).sin()) / (K - A).sin()
        e = ty - ((H - M) / 2).tan()
        h = 2 * (delta.sin() - t3 * delta.cos())
        xi = e + (l * (H - K).sin() - h * (H - omega).sin()) / (H - M).sin()
        margin = l * (M - K).sin() - h * (M - omega).sin()
        rr = B * (1 - k)
        norm = (px * px + py * py).sqrt()
        norm2 = (
            (T * tau.sin() + B * alpha.sin()) ** 2
            + (-T * tau.cos() + B * alpha.cos()) ** 2
        ).sqrt()
        r3 = (T * tau.sin() + B * b.sin()) ** 2 + (-T * tau.cos() + B * b.cos()) ** 2
        assert 0 < xi < ty and margin > 0 and l > 0
        assert omega - gamma < q < omega + gamma
        assert q < arb(".16") and v < arb(".94")
        assert (k * v.sin()).acos() > arb(".45")
        assert H - M < pi and M - K < pi and -pi / 2 < alpha - 2 * i < alpha < 0
        assert H < pi + J and D < pi + J
        assert J - A < pi and K - A < pi and M - omega + gamma < pi
        assert 0 < r3 < 1 and 1 - rr > norm and 1 - rr > norm2
        assert b < 0 and alpha > -arb(".14")
        assert abs(L(v) + L(w)) < arb(".04")
        assert 0 < q - (L(v) - L(w)) / 2 < arb(".2")
        print("Pair and cone signs verified")

        G = lambda v: (k * v.sin()).asin()
        slope = lambda v: 1 - k * v.cos() / G(v).cos()
        z0 = (pi - p) / 2
        aa = slope(z0) / slope(p)
        val = 2 * (1 - aa) / (1 - aa / 2)
        dx = pi / 2 - i
        Q = i.cos() * ((dx - G(p)).tan() + (G(p) - dx / 2).tan())
        V = i.cos() * ((dx / 2).tan() + (G(z0) - dx / 2).tan())
        assert val < arb("1.47") and 2 * Q > arb("1.63") and V > arb("1.16")
        assert G(p) < dx < 2 * G(z0)
        assert 1 - rr > 0
        print("Local full comparison verified")
    return f, cut - full, gap


def evaluate(x):
    def along(j, extra=False):
        return circles(
            *[
                arb_series([v, int(i == j) + int(extra and i == 3)])
                for i, v in enumerate(x)
            ]
        )

    axes = [along(j) for j in range(4)]
    vals = [v[0] for v in axes[0]] + [axes[3][1][1]]
    jac = [[axis[j][1] for axis in axes] for j in range(3)]
    # Mixed derivatives of the difference by polarization.
    jac.append(
        [along(i, True)[1][2] - axes[i][1][2] - axes[3][1][2] for i in range(3)]
        + [2 * axes[3][1][2]]
    )
    return vals, jac


def verify():
    c = [
        arb(n)
        for n in (
            ".4907077588977218154199790119351321307913273",
            ".504614434418987550619428270745996397973573",
            "1.20483551013580951254592978866466597083535",
            ".154958499465740421820942528858239223569136",
        )
    ]
    radius = arb("1e-31")
    x = [v + arb("0 +/- 1.001e-31") for v in c]
    assert arb(".490707758897721815419979") < x[0] < arb(".490707758897721815419980")
    assert arb(".504614434418987550619428") < x[1] < arb(".504614434418987550619429")
    circles(*x, check=True)
    # The variable shift varies the largest half-gap at fixed R.
    assert circles(*x, shift=arb_series([0, 1]))[1][1] > arb(".2")
    f, _ = evaluate(c)
    _, J = evaluate(x)
    A = arb_mat(J)
    B = A.inv()
    ident = arb_mat([[int(i == j) for i in range(4)] for j in range(4)])
    off = B * arb_mat([[v] for v in f])
    residual = ident - B * A
    for i in range(4):
        assert sum(abs(residual[i, j]) for j in range(4)) < arb(".01")
        assert abs(off[i, 0]) < radius / 2
    assert J[0][2] > 0 and J[2][3] > 2
    assert -arb(".65") < J[3][3] < -arb(".64")
    velocities = arb_mat([v[1:] for v in J[:3]]).inv() * arb_mat(
        [[-v[0]] for v in J[:3]]
    )
    gR = J[1][1] - J[1][2] * J[0][1] / J[0][2] - J[1][3] * J[2][1] / J[2][3]
    hR = J[3][1] - J[3][3] * J[2][1] / J[2][3]
    sign = J[3][0] + sum(J[3][j + 1] * velocities[j, 0] for j in range(3))
    assert 103 < gR < 104 and -57 < hR < -56 and 5 < sign < 6
    assert arb(".10235380368639") < -sign / hR < arb(".10235380368641")
    profit = -sign * sign / (2 * J[3][3])
    shift = profit / gR
    assert arb("25.998549274899") < profit < arb("25.998549274900")
    assert arb(".25157385128057") < shift < arb(".25157385128058")
    print("At equal models", profit.str(18), "Radius difference", shift.str(18))
    print("Root", *(a.str(27) for a in x))
    print("R derivatives", gR.str(14), hR.str(14))
    print("Derivative at model tie", sign.str(14))
    print("Width coefficient", (-sign / hR).str(15))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verify()
