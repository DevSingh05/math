"""Simultaneous zero and opening of the asymmetric six-arc interval.

Use python-flint 0.9.0 with assertions enabled.
"""

from flint import arb, arb_mat, arb_series, ctx

ctx.prec = 288
ctx.cap = 3
pi = arb.pi()


def geometry(t, R, p, q, r, check=False):
    s = 1 - t
    x = (1 - 2 * t) / (2 * s)
    y = 1 - x
    B = 1 / (2 * x)
    i = x.asin()
    k = R / s
    a = (1 / (2 * R)).asin()
    tau = pi / 2 - a
    z = (pi - a) / 2
    T = B * k

    def g(v):
        return v - (k * v.sin()).asin()

    def side(h):
        X = -h.sin()
        Y = 2 * k * a.sin() - h.cos()
        n = (X * X + Y * Y).sqrt()
        d = (X / Y).atan() + ((n * n + 1 - 1 / B / B) / (2 * n)).acos()
        c = (B * (d.sin() - X)).asin()
        if check:
            assert X > 0 and Y > 0 and d.cos() > Y and 0 < d < c < pi / 2
        return c, d

    # q is the tilt of the third disk, Q the auxiliary tilt
    # giving the point on the lower prescribed disk.
    Q = q + r
    v, w = z + Q / 2, z - Q / 2
    b = g(w) - tau
    cm, dm = side(b)
    alpha = 2 * i - dm
    cp, dp = side(alpha)
    px = T * tau.sin() + B * (alpha - 2 * i).sin()
    py = -T * tau.cos() + B * (alpha - 2 * i).cos()

    M = pi / 2 - cm
    H = alpha + pi / 2 - 2 * i
    K = alpha - i
    A = alpha - pi / 2
    C = dp - pi / 2
    D = pi / 2 - b
    J = cp - pi / 2
    X = px + T * q.cos()
    Y = -py + T * q.sin()
    h = (X * X + Y * Y).sqrt()
    omega = (Y / X).atan()
    delta = ((B * B - h * h - 1) / (2 * h)).acos()
    gamma = (delta.sin() / B).asin()
    per = B * (2 * i + dp + b + 2 * gamma) + pi / 2 + M - cp - 2 * delta
    s1 = omega - delta - K
    s2 = M - omega - delta
    f = g(p) + g((pi - p) / 2) - 2 * i
    full = 2 * B * (2 * i + g((pi - p) / 2))

    if check:
        rho = (arb(3) / 4 - t).sqrt() - (1 - 2 * t) / (2 * arb(3).sqrt())
        beta = y.asin()
        a0 = beta + 2 * i - (2 * x * (beta + i).cos()).asin()
        assert rho < R < 1 / (2 * a0.sin()) and R < s
        assert pi / 3 < p < a and 0 < w < v < a
        assert arb(".99642") < k < arb(".99643")
        assert arb("1.48776") < a < arb("1.48781")
        assert 0 < M < pi / 2 and 0 < M - omega < arb(".4")
        assert X > 0 and Y > 0 and 0 < gamma < delta < arb(".4")
        assert (
            -pi
            < A
            < C
            < J
            < K
            < 0
            < omega - delta
            < omega - gamma
            < q
            < omega + gamma
            < M
            < H
            < D
            < pi + C
        )
        assert pi + A > H and H < pi / 2 < D and A < -pi / 2
        assert K - A < pi and D - M < pi and H - K < pi and J - C < pi
        assert pi / 2 - H < arb(".2") and pi / 2 + C < arb(".2")
        assert s1 > arb(".14") and h < T
        assert omega - gamma - A < pi and D - omega - gamma < pi
        assert alpha < 0 and b < 0 and H - K > 0
        assert 0 < q < arb(".3") and -pi / 2 < alpha - 2 * i < 0
        ax = T * a.cos() + B * alpha.sin()
        ay = -T * a.sin() + B * alpha.cos()
        yx = T * a.cos() + B * b.sin()
        yy = T * a.sin() - B * b.cos()
        radial = 1 - B * (1 - k)
        assert px < 0 < ax and yx > 0 and abs(ay) < arb(".4") and abs(yy) < arb(".4")
        assert radial > 0
        assert px * px + py * py < radial**2 and ax * ax + ay * ay < radial**2
        assert yx * yx + yy * yy < radial**2
        tZ = ((J - C) / 2).tan()
        d0 = (1 - (J - A).cos() - tZ * (J - A).sin()) / (K - A).sin()
        c3 = ((delta - gamma) / 2).tan()
        m0 = 2 * (delta.sin() - c3 * delta.cos())
        assert (
            d0 > 0
            and m0 > 0
            and d0 * (M - K).sin() - m0 * (M - omega).sin() > arb(".01")
        )
        assert arb("2.75497692299665") < full < arb("2.75497692299666")
        print("Full perimeter", full.str(24))
    return f, per - full, s2


def calc(x):
    def along(i, j=None):
        return geometry(
            *[arb_series([v, int(i == m) + int(j == m)]) for m, v in enumerate(x)]
            + [arb_series([0, int(i == 4) + int(j == 4)])]
        )

    cols = [along(i) for i in range(5)]
    vals = [cols[0][0][0], cols[0][1][0], cols[3][1][1], cols[4][1][1]]

    def partial(i, j):
        if i == j:
            return 2 * cols[i][1][2]
        return along(i, j)[1][2] - cols[i][1][2] - cols[j][1][2]

    jac = [[col[m][1] for col in cols] for m in (0, 1)]
    jac.extend([[partial(i, j) for j in range(5)] for i in (3, 4)])
    return vals, jac, cols[4][2][1]


def verify():
    c = [
        arb(s)
        for s in (
            ".4964719813027565407723512407767776683864755",
            ".501727096442198723785905874701720903610766",
            "1.18544142472862716545881829693281338245241",
            ".27321948585392779351475299043616463214109",
        )
    ]
    rad = arb("1e-34")
    x = [v + arb("0 +/- 1.001e-34") for v in c]
    for v, d in zip(
        x,
        (
            496471981302756540772351,
            501727096442198723785905,
            1185441424728627165458818,
            273219485853927793514752,
        ),
    ):
        assert d < v * 10**24 < d + 1
    geometry(*x, arb(0), check=True)
    f, _, _ = calc(c)
    _, j, z = calc(x)
    assert z > 1
    print("Root", *(v.str(28) for v in x))
    print("Second slack derivative", z.str(18))
    a = arb_mat([row[:4] for row in j])
    b = a.inv()
    off = b * arb_mat([[v] for v in f])
    res = arb_mat([[int(m == n) for m in range(4)] for n in range(4)]) - b * a
    # Inverse and derivatives are enclosed on the full parameter box.
    for m in range(4):
        assert sum(abs(res[m, n]) for n in range(4)) < arb(".01")
        assert abs(off[m, 0]) < rad / 2
    # Continue the three boundary equations f=F=F_q=0 at r=0.
    assert j[0][2] > 0
    assert -arb(".44") < j[2][3] < -arb(".43")
    vel = arb_mat([row[1:4] for row in j[:3]]).inv() * arb_mat(
        [[-row[0]] for row in j[:3]]
    )
    gain = j[1][1] - j[1][2] * j[0][1] / j[0][2]
    shift = j[3][1] - j[3][3] * j[2][1] / j[2][3]
    slope = j[3][0] + sum(j[3][i + 1] * vel[i, 0] for i in range(3))
    hess = j[3][4] - j[2][4] ** 2 / j[2][3]
    assert -arb(".087") < hess < -arb(".086")
    assert 362 < gain < 363 and -17 < shift < -16 and 2 < slope < 3
    width = -slope / shift
    prof = -(slope**2) / (2 * hess)
    diff = prof / gain
    jump = -(shift**2) / hess
    assert arb(".14966118462039") < width < arb(".14966118462040")
    assert arb("34.13636037140") < prof < arb("34.13636037142")
    assert arb(".09412386641747") < diff < arb(".09412386641749")
    assert 3048 < jump < 3049
    print("Boundary value and release slopes", gain.str(17), shift.str(17))
    print("Change along the model tie", slope.str(17))
    print("Reduced curvature", hess.str(17))
    print("Width coefficient", width.str(17))
    print("Quadratic gain and radius shift", prof.str(17), diff.str(17))
    print("Jump in the second derivative", jump.str(17))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verify()
