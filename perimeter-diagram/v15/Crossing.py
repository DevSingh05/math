"""Certified comparison of the two possible winners on the terminal strip."""

from Two import C, I, S, add, half, onehalf, sub, root, num


def slope(k, z):
    # K(x), given z = sin(x) at an acute x.
    V = C(k * z)
    return (1 - k * k) / (V * (V + k * C(z)))


def endpoint(t):
    # Enclose the h derivative at h=0, and the outer end of the strip.
    y = 1 / (2 * (1 - t))
    x = 1 - y
    a = add(y, x)
    k = y / a
    delta = 2 * (1 - slope(k, add(a, a)) / slope(k, a))
    delta = delta - 2 * C(x) * y / (C(y) + a)
    assert delta < x * (num(52) / 1000)
    e = num(1) / 1000
    A = 1 / (2 * (1 / (2 * a) - e))
    assert A < 1
    sin_h = 2 * e * a * A * (A + a) / (A * C(a) + a * C(A))
    assert num(45) / 10000 < sin_h < num(459) / 100000


def curvature(t, H):
    # H = sin(h). Other lower case angle variables also store sines.
    y = 1 / (2 * (1 - t))
    x = 1 - y
    B = 1 / (2 * x)
    a = add(add(y, x), H)
    ca = C(a)
    k = y / a
    kp = -(k * ca / a)
    kpp = k * (1 + 2 * ca * ca / (a * a))
    m = 2 * a * ca
    j = sub(x, H)
    cotv = (C(j) - k) / j
    v = 1 / root(1 + cotv * cotv)
    w = add(a, v)
    assert half(a) < v and ca * C(v) < a * v
    assert sub(a, v) < num(329) / 10000

    def D(z, u):
        V = C(k * z)
        d = kp * z + k * C(z) * u
        e = kpp * z + 2 * kp * C(z) * u - k * z * u * u
        return (e + k * z * d * d * (1 / (V * V))) * (1 / V)

    vp = (-1 + kp * v * (1 / C(k * v))) * (1 / slope(k, v))
    vpp = D(v, vp) * (1 / slope(k, v))
    wp = -1 - vp

    # X,Y give the center difference for the symmetric cut.
    N = 2 * B * y
    X = onehalf - N * ca
    Y = N * a - B * C(x)
    L2 = X * X + Y * Y
    cos = (B * B + 1 - L2) / (2 * B)
    sin = C(cos)
    p = sin / (1 + cos)
    u = 1 - B * cos
    sc = (u * X + B * sin * Y) * (1 / L2)
    cc = (B * sin * X - u * Y) * (1 / L2)
    sb = (sc - X) * (1 / B)
    cb = (cc + Y) * (1 / B)
    b1 = 2 * y * (ca * cc - a * sc) * (1 / sin)
    c1 = N * (ca * cb - a * sb) * (1 / sin)
    F2 = N * ((sc - p * cc) * a - (cc + p * sc) * ca)
    F2 = F2 - p * (B * b1 * b1 + c1 * c1)
    second = 2 * (F2 + B * (slope(k, w) * vpp + D(w, wp) - D(m, -2)))
    assert second < -140


def cells(l, r, n):
    for i in range(n):
        yield I(l + (r - l) * i // n, l + (r - l) * (i + 1) // n)


if __name__ == "__main__":
    for t in cells(S * 42315 // 100000, S * 424 // 1000, 64):
        endpoint(t)
        for H in cells(0, S * 46 // 10000, 8):
            curvature(t, H)
    print("Endpoint bounds verified on 64 slabs.")
    print("Second derivative below -140 on 512 rectangles.")
