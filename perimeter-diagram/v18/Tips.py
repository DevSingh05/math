"""Incident angles for the clipped left vertex, in units of the inner diameter."""

from Two import I, S, C, sub, add, root, num, half


def unit(n):
    return I(n * S // 10**6)


def portion(a, b, n):
    for j in range(n):
        yield I(
            (a * n + (b - a) * j) * S // (n * 10**6),
            (a * n + (b - a) * (j + 1)) * S // (n * 10**6),
        )


def cell(t, L, r, q):
    # r and q are sin(u-a0) and sin(q/2), respectively.
    s = 1 - t
    B = s / (1 - 2 * t)
    y = 1 / (2 * s)
    x = 1 - y
    a0 = sub(add(y, add(x, x)), 2 * x * C(add(y, x)))
    R0 = 1 / (2 * a0)
    R = R0 - L
    k = R / s
    a = 1 / (2 * R)
    u = add(a0, r)
    w = half(u)

    def K(v):
        return 1 - k * C(v) / C(k * v)

    ud = (u / C(k * u) + w / C(k * w)) / (s * (K(u) - K(w) / 2))
    ad = a / (R * C(a))
    assert unit(523610) < R0 < unit(523630)
    assert unit(957000) < k < unit(958000)
    assert unit(5810000) < B < unit(5830000)
    assert ud < num(28) and ad < num(7)
    assert k * half(a) > unit(700000)
    assert C(sub(a, y)) > unit(900000)
    assert unit(290000) < C(u) < unit(310000)
    f = []
    for sign in (1, -1):
        v = add(w, sign * q)
        assert v < u and unit(107000) < K(v) < unit(112000)
        F = sub(v, k * v)
        assert unit(54000) < F < unit(58000)
        f.append(F)
        pa = -sub(C(u), F)
        N = 2 * k * u - C(pa)
        radius = N * N + pa * pa
        cs = (B * (1 - radius) + 1 / B) * (num(1) / 2)
        assert num(0) < cs < num(1)
        ss = C(cs)
        d = (-pa * (1 - cs / B) + N * ss / B) * (1 / radius)
        dc = (N * (1 - cs / B) + pa * ss * (1 / B)) * (1 / radius)
        c = (-pa * (cs - 1 / B) + N * ss) * (1 / radius)
        cc = (N * (cs - 1 / B) + pa * ss) * (1 / radius)
        assert -unit(250000) < pa < -unit(240000)
        assert unit(400000) < d < unit(420000) and num(0) < dc
        assert unit(930000) < c < unit(970000) and unit(310000) < cc < unit(341000)
        qnorm = B * B * ((1 - k) * (1 - k) + 2 * k * F * F / (1 + C(F)))
        assert qnorm < unit(180000)
    chi = B * root((1 - C(f[0]) * C(f[1]) + f[0] * f[1]) / 2)
    assert unit(316000) < chi < unit(336000)
    assert B * (1 - k) < unit(260000)


if __name__ == "__main__":
    # The last two coordinates are sin(u-a0), sin(q/2).
    for t in portion(452970, 453000, 30):
        cell(t, I(0, unit(30).hi), I(-unit(900).hi, unit(210).hi), I(0, unit(1100).hi))
    print("30 strips verified")
