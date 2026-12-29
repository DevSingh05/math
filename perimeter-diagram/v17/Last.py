"""Strict slope comparison in the last rectangles at the one-unit threshold."""

from Two import I, S, C, root, num, add, sub, half


def ratio(n):
    return I(n * S // 10**6)


def hull(a, b):
    return I(min(a.lo, b.lo), max(a.hi, b.hi))


def check(t):
    s = 1 - t
    y = 1 / (2 * s)
    x = 1 - y
    T = add(y, add(x, x))
    Y = 2 * x * C(add(y, x))
    a0 = sub(T, Y)
    R0 = 1 / (2 * a0)
    assert ratio(523618) < R0 < ratio(523628)
    R = hull(ratio(523618), R0)
    k = R / s
    a = 1 / (2 * R)
    us = hull(sub(a0, ratio(310)), a0)
    z = half(a)
    zs = half(us)
    theta = I(0, 9 * S // 10000)
    v = add(z, theta)
    assert 1 - x < 2 * k * k * sub(z, theta) * sub(z, theta)

    def K(j):
        return 1 - k * C(j) / C(k * j)

    def Kp(j):
        c = C(k * j)
        return k * (1 - k * k) * j / (c * c * c)

    def Kd(j):
        c = C(k * j)
        return C(j) / (s * c * c * c)

    ad = a / (R * C(a))
    ud = -((us / C(k * us) + zs / C(k * zs)) / (s * (K(us) - K(zs) / 2)))
    assert -ratio(28000000) < ud < num(0)
    p = hull(us, a)
    q = hull(z, zs)
    h = K(q) / K(p)
    A = 2 * (1 - h) / (1 - h / 2)
    pd = Kd(p) + (Kp(p) * ad + Kp(p) * ud) * ratio(500000)
    qd = Kd(q) - (Kp(q) * ad + Kp(q) * ud) * ratio(250000)
    hd = (qd - h * pd) * (1 / K(p))
    Ad = -hd * (1 / ((1 - h / 2) * (1 - h / 2)))
    span = hull(sub(q, theta), add(q, theta))
    assert Kp(span) / K(span) < ratio(2400000)
    assert (ad - ud) * K(p) * (1 - h / 2) / K(z) < num(90)

    # F=sin d, D=tan(d/2), L=sin epsilon
    t0 = sub(a, y)
    t1 = sub(v, k * v)
    tmax = root((1 - C(t0) * C(t1) + t0 * t1) / 2)
    F = C(tmax)
    D = F / (1 + tmax)

    def single(j):
        c = k * j / C(k * j)
        return F * (D + (c - D) / (1 + c * D))

    c = single(us)
    V = single(v)
    halfs = root((1 - tmax) / 2)
    cc = C(halfs)
    quarter = root((1 - root((1 + x) / 2)) / 2)
    L = sub(k * us, 3 * quarter - 4 * quarter * quarter * quarter)
    assert num(0) < L
    den = cc + 1 - 2 * L * L
    Q = 2 * F * halfs / den
    assert ratio(750000) < Q < V < c
    P = Q * (c - V) / (c - Q)
    assert A - V - P < ratio(120000)
    assert ratio(610000) < V + 2 * (1 - ratio(2400)) - 2 - P
    Qd = Q * (tmax / F + cc / (2 * halfs) + halfs / (2 * den))
    Qe = Q * 4 * L * C(L) / den
    epsd = (k * C(us) * ud - us / s) * (1 / C(k * us))
    d1 = -(ad - K(v) * ad / 2 + v / (s * C(k * v))) * ratio(500000)
    assert 2 * Qd * d1 + 2 * Qe * epsd - Ad > num(19)
    assert Qd * K(v) < ratio(120000)


if __name__ == "__main__":
    for j in range(30):
        check(I((4529700 + j) * S // 10**7, (4529701 + j) * S // 10**7))
    print("30 depth intervals verified")
