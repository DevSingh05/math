"""Stationary model equality from t3 to t4 by a uniform contraction.

Requires python-flint 0.9.0. Use assertions throughout.
"""

from flint import ctx, arb, arb_series, arb_mat

ctx.prec = 112
ctx.cap = 2
pi = arb.pi()


def geom(e, y, p, q, check=False):
    x = e * e
    k = 1 - 2 * x * y
    A = x.asin() / (2 * x)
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

    def side(h):
        cd = 2 * (-(h / 2).sin() * (1 - x).sqrt() / e).asin()
        d = (-h.sin() / (1 - 2 * x + 2 * (h / 2).sin() ** 2)).atan() + (
            2 * x * cd.sin() / (1 - 2 * x * cd.cos())
        ).atan()
        c = d + cd
        return c, d, (x * c.sin() / ((d - h) / 2).cos()).asin() / x

    w = (pi / 2 + tau - q) / 2
    b = g(w) - tau
    cm, dm, m = side(b)
    alpha = 2 * x.asin() - dm
    cp, dp, r = side(alpha)
    theta = q + g(w)
    M = pi / 2 - cm
    K = alpha - x.asin()
    delta0 = M - theta
    gamma = (2 * x * delta0.sin() / (1 - 2 * x * delta0.cos())).atan()
    W = m + r + cm - cp + 2 * theta + (1 / x - 2) * gamma
    f = (g(p) + g((pi - p) / 2) - 4 * x * A) / (2 * x)
    P = 4 * A + g((pi - p) / 2) / x
    # gp is g'(w)/x. Each leading B denotes multiplication by B.
    gp = (4 * y * (1 - x * y)) / (
        (1 - (k * w.sin()) ** 2).sqrt()
        * ((1 - (k * w.sin()) ** 2).sqrt() + k * w.cos())
    )
    B_bq = -gp / 4
    B_aq = B_bq * (cm - b).sin() / (cm - dm).sin()
    B_dpq = -B_aq * (cp - alpha).sin() / (cp - dp).sin()
    cmq = -B_bq * (dm - b).sin() / (cm - dm).sin()
    cpq = -B_aq * (dp - alpha).sin() / (cp - dp).sin()
    tq = 1 + 2 * x * B_bq
    factor = (
        (1 - 2 * x) * (delta0.cos() - 2 * x) / (1 - 4 * x * delta0.cos() + 4 * x * x)
    )
    qgrad = B_dpq + B_bq + cmq - cpq + 2 * tq - 2 * factor * (cmq + tq)
    if check:
        u = pi / 2 - tau
        t = (1 - 2 * x) / (2 * (1 - x))
        R = k * (1 - t)
        i = x.asin()
        a0 = (1 - x).asin() + 2 * i - (2 * x * ((1 - x).asin() + i).cos()).asin()
        R0 = 1 / (2 * a0.sin())
        rho = (arb(3) / 4 - t).sqrt() - (1 - 2 * t) / (2 * arb(3).sqrt())
        v = w + q
        assert rho < R < R0 and R < 1 - t and pi / 3 < p < u and 0 < w < v < u
        assert b < 0 and alpha < 0 and 0 < dm < cm < pi / 2 and 0 < dp < cp < pi / 2
        assert dm.cos() > 2 * (1 - x) - b.cos() and dp.cos() > 2 * (1 - x) - alpha.cos()
        assert (
            0 < delta0 < arb(".4") and 0 < gamma < delta0 and delta0 + gamma < arb(".4")
        )
        A = alpha - pi / 2
        H = pi / 2 - dm
        C = dp - pi / 2
        D = pi / 2 - b
        J = cp - pi / 2
        omega = theta - gamma
        delta = delta0 + gamma
        assert -pi < A < C < J < K < 0 < omega - gamma < q < theta < M < H < D < pi + C
        assert H < pi + A and A < -pi / 2 and H < pi / 2 < D
        assert pi / 2 - H < arb(".2") and pi / 2 + C < arb(".2") and H - K < pi
        assert (
            M - K < pi
            and D - omega - gamma < pi
            and J - A < pi
            and M - omega + gamma < pi
        )

        yy = B * (1 - x)
        half = g(w) / 2
        yx = -y * tau.sin() + 2 * B * half.sin() * (half - tau).cos()
        px = yx - cm.sin()
        py = -yy + B * dm.cos()
        ax = px + K.cos()
        ay = -yy + B * alpha.cos()

        yy = yy - B * b.cos()
        assert px < 0 < ax and yx > 0 and abs(ay) < arb(".4") and abs(yy) < arb(".4")
        assert all(
            vv < (1 - y) ** 2
            for vv in (px * px + py * py, ax * ax + ay * ay, yx * yx + yy * yy)
        )
        if check == "strip":
            assert (
                -arb(".2") < b
                and -arb(".2") < alpha
                and tau < arb(".2")
                and dm < arb(".2")
                and dp < arb(".2")
            )
            return
        tz = ((J - C) / 2).tan()
        ty = ((D - M) / 2).tan()
        d0 = (1 - (J - A).cos() - tz * (J - A).sin()) / (K - A).sin()
        e0 = ty - ((H - M) / 2).tan()
        m0 = 2 * (delta.sin() - (delta0 / 2).tan() * delta.cos())
        xi = e0 + (d0 * (H - K).sin() - m0 * (H - omega).sin()) / (H - M).sin()
        margin = d0 * (M - K).sin() - m0 * (M - omega).sin()
        assert d0 > 0 and m0 > 0 and xi < ty and margin > 0
        assert W > arb("2.70") and 0 < q < arb(".3") and pi / 2 > omega > 0

        tu = -x * gp / 2
        bu = 1 + tu
        l = 2 * k * tau.sin()
        dmu = (l * cm.cos() - (cm - b).sin() * bu) / (cm - dm).sin()
        cmu = B * (l * dm.cos() - (dm - b).sin() * bu) / (cm - dm).sin()
        dpu = (l * cp.cos() + (cp - alpha).sin() * dmu) / (cp - dp).sin()
        cpu = B * (l * dp.cos() + (dp - alpha).sin() * dmu) / (cp - dp).sin()

        Wu = B * (dpu + bu) + cmu - cpu + 2 * tu - 2 * factor * (cmu + tu)
        assert Wu > arb(".05"), Wu
        z = (pi - p) / 2
        G = lambda v: (k * v.sin()).asin()
        Kp = lambda v: 1 - k * v.cos() / (1 - (k * v.sin()) ** 2).sqrt()
        assert G(z) > arb(".94") and p - G(p) < arb(".024")
        assert Kp(z) / Kp(p) > arb(".408")
        assert omega - gamma - A < pi and delta < arb(".4")
        assert 0 < y < arb(".26") and arb(".25") < y
        assert -arb(".2") < b and -arb(".2") < alpha and tau < arb(".2")
        assert dm < arb(".2") and dp < arb(".2")
        assert 0 < cm - b < pi and B_aq < 0
        assert omega - gamma > 0 and J - C < pi and D - M < pi
    return (
        f,
        W - P,
        qgrad,
        2 * (theta - gamma) - M - K,
        (gamma - g(w)) / (2 * x),
        W,
        theta - 2 * gamma,
        delta0,
    )


def diff(s):
    def col(i):
        return geom(*[arb_series([v, int(k == i)]) for k, v in enumerate(s)])

    cols = [col(i) for i in range(4)]
    J = arb_mat([[c[a][1] for c in cols] for a in range(5)])
    f = arb_mat([[cols[0][j][0]] for j in range(3)])
    return J, f


def mat(J, rows, cols):
    return arb_mat([[J[i, j] for j in cols] for i in rows])


def solve(e, guess, n=5):
    s = [e] + guess
    for it in range(n):
        J, f = diff(s)
        ds = mat(J, range(3), [1, 2, 3]).inv() * f
        for i in range(3):
            s[i + 1] = (s[i + 1] - ds[i, 0]).mid()
    return s


def test(n, extra=None):
    roots = []
    for digits in [
        (
            "490707758897721815419979",
            "504614434418987550619428",
            "1.20483551013580951",
            ".15495849946574042",
        ),
        (
            "496471981302756540772351",
            "501727096442198723785905",
            "1.18544142472862716",
            ".27321948585392779",
        ),
    ]:
        t, R = [arb("." + d + " +/- 1.01e-24") for d in digits[:2]]
        p, q = [arb(d + " +/- 1.1e-17") for d in digits[2:]]
        x = (1 - 2 * t) / (2 - 2 * t)
        roots.append((x.sqrt(), [(1 - R / (1 - t)) / (2 * x), p, q]))
    attached = set()
    old = None
    N = arb(n)
    dt = arb(".0514") / N
    for j in range(n):
        e0 = arb(".0837") + j * dt
        if old is None:
            old = solve(e0, [arb(".253"), arb("1.2"), arb(".2")], 6)[1:]
        point = solve(e0 + dt, old, 3)[1:]
        delta = [b - a for a, b in zip(old, point)]
        W = arb(".5") * dt
        box = [e0 + dt * arb(".5 +/- .5")] + [
            a + d * arb(".5 +/- .5") + arb(0, W) for a, d in zip(old, delta)
        ]
        geom(*box, check=True)
        for a, (e, soln) in enumerate(roots):
            if e0 < e < e0 + dt:
                for v, base, d in zip(soln, old, delta):
                    assert abs(v - base - d * ((e - e0) / dt)) < W / 2
                print("Anchor", a, "in cell", j)
                attached.add(a)
        J, _ = diff(box)
        f = arb_mat([[val] for val in geom(e0, *old)[:3]])
        A = mat(J, range(3), [1, 2, 3])
        B = arb_mat([[A[a, b].mid() for b in range(3)] for a in range(3)]).inv()
        resid = arb_mat([[int(a == b) for b in range(3)] for a in range(3)]) - B * A
        shift = B * f
        err = B * (mat(J, range(3), [0]) * dt + A * arb_mat([[d] for d in delta]))
        for i in range(3):
            lhs = (
                abs(shift[i, 0])
                + abs(err[i, 0])
                + W * sum(abs(resid[i, k]) for k in range(3))
            )
            assert lhs < W, (n, j, i, lhs / W, err[i, 0] / W)
        # On the exact graph, the second equation has zero q derivative.
        J[1, 3] = 0
        vel = mat(J, range(3), [1, 2, 3]).inv() * (-mat(J, range(3), [0]))
        vec = (
            [J[0, 2], J[1, 1] - J[1, 2] * J[0, 1] / J[0, 2], J[2, 3]]
            + [vel[i, 0] for i in range(3)]
            + [J[i, 0] + sum(J[i, k + 1] * vel[k, 0] for k in range(3)) for i in (3, 4)]
        )

        assert vec[3] < 0 and vec[4] > 0 and vec[5] < 0
        assert (
            vec[0] > 1
            and vec[1] < -1
            and vec[2] < -arb(".3")
            and vec[6] < 0
            and vec[7] > 0
        ), (n, j, vec)
        e = box[0]
        slope = -(1 - 2 * box[1]) + e * (1 - e * e) * vec[3]
        assert -arb(".53") < slope < -arb(".48")
        if extra is not None:
            extra(*box, vec[1])
        old = point
    assert attached == {0, 1}
    print(n, "cells passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    test(4096)
