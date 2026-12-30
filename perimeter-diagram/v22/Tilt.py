"""Local exclusion around the four-arc and five-arc contact triples.

Requires python-flint 0.9.0, with assertions enabled.
The two auxiliary series use independent variables u and q.
"""

from flint import arb, ctx, arb_series

ctx.prec = 180
ctx.cap = 3
pi = arb.pi()


I = arb


def span(l, r):
    return I(l).union(I(r))


t = span(".490707758897721815419979", ".490707758897721815419980")
R = span(".504614434418987550619428", ".504614434418987550619429")
q0 = span(".154958499465740421820942", ".154958499465740421820943")
s = 1 - t
B = s / (1 - 2 * t)
k = R / s
T = B * k
i = (1 / (2 * B)).asin()
a = (1 / (2 * R)).asin()


def formula(u, q, check=False):
    tau = pi / 2 - u
    z = (pi - u) / 2
    v, w = z + q / 2, z - q / 2

    def G(x):
        return (k * x.sin()).asin()

    def L(x):
        return x - G(x)

    b = L(w) - tau

    def side(e):
        # Solve Bp(d)-p(c)=B(X,Y) in the reflected frame.
        X = -e.sin()
        Y = 2 * k * u.sin() - e.cos()
        r2 = X * X + Y * Y
        cd = (B * (1 - r2) + 1 / B) / 2
        sd = (1 - cd * cd).sqrt()
        sd1 = ((1 - cd / B) * X + sd * Y / B) / r2
        cd1 = ((1 - cd / B) * Y - sd * X / B) / r2
        sc1 = ((cd - 1 / B) * X + sd * Y) / r2
        cc1 = ((cd - 1 / B) * Y - sd * X) / r2
        c = cc1.acos()
        d = sd1.asin()
        if check:
            assert (
                0 < d < c < pi / 2
                and sc1 > 0
                and cd1 > 0
                and X > 0
                and Y > 0
                and 0 < cd < 1
            )
        return c, d

    cm, dm = side(b)
    alpha = 2 * i - dm
    cp, dp = side(alpha)
    A = alpha - pi / 2
    H = pi / 2 - dm
    C = dp - pi / 2
    D = pi / 2 - b
    J = cp - pi / 2
    Q = alpha - i
    M = pi / 2 - cm
    px = T * tau.sin() - B * dm.sin()
    py = -T * tau.cos() + B * dm.cos()
    ax = T * tau.sin() + B * alpha.sin()
    ay = -T * tau.cos() + B * alpha.cos()
    yx = T * tau.sin() + B * b.sin()
    yy = T * tau.cos() - B * b.cos()
    X = px + T * q.cos()
    Y = -py + T * q.sin()

    # The point Y of the chain belongs to the third circle,
    # so the second cut angle follows from the angle of PY.
    omega = (Y / X).atan()
    delta = M - omega
    gamma = (delta.sin() / B).asin()
    gap = 2 * omega - M - Q
    value = B * (2 * i + dp + b + 2 * gamma) + pi - cp - cm - 2 * delta
    if not check:
        return value, gap
    assert X > 0 and Y > 0 and X * X + Y * Y > 4 and pi / 3 < u and 0 < w < v < u
    assert (
        -pi < A < C < J < Q < 0 < omega - gamma < q < omega + gamma < M < H < D < pi + C
    )
    assert H < A + pi and Q - A < pi and D - M < pi
    assert omega - gamma - A < pi and D - omega - gamma < pi and H - Q < pi
    assert A < -pi / 2 and H < pi / 2 < D
    assert (pi / 2 - H) < I(".2") and pi / 2 + C < I(".2")
    assert 0 < gamma < delta < I(".4")
    assert abs(ay) < I(".4") and abs(yy) < I(".4")
    inrad = B * (1 - k)

    def radial(a, b):
        return 1 - inrad - (a * a + b * b).sqrt()

    assert radial(px, py) > I(".005") and radial(ax, ay) > I(".1")
    assert radial(yx, yy) > I(".1")
    assert px < 0 < ax and yx > 0
    assert (k * v.sin()).acos() > I(".45")
    assert abs(alpha - L(v) + tau) < I(".01")
    assert abs(alpha - 2 * i) < pi / 2
    tz = ((J - C) / 2).tan()
    ty = ((D - M) / 2).tan()
    tu = ((H - M) / 2).tan()
    c3 = ((delta - gamma) / 2).tan()
    d = (1 - (J - A).cos() - tz * (J - A).sin()) / (Q - A).sin()
    e = ty - tu
    m = 2 * (delta.sin() - c3 * delta.cos())

    def support(a):
        # Here a is the change in the top jump, not the half-gap.
        xi = e + ((d - a) * (H - Q).sin() - m * (H - omega).sin()) / (H - M).sin()
        margin = (d - a) * (M - Q).sin() - m * (M - omega).sin()
        left = c3 + a * (Q - A).sin() / (omega - gamma - A).sin()
        right = c3 + xi * (D - M).sin() / (D - omega - gamma).sin()
        charge = T * (
            left * (q - omega + gamma).sin()
            + right * (q - omega - gamma).sin()
            + 2 * gamma.sin() * (q - omega).sin()
        )

        return xi, margin, charge / T, left + right + 2 * gamma

    v1 = support(I(0))
    assert d > 0 and v1[0] > 0 and v1[0] < ty and v1[1] > 0
    return d, ty, support(I(".0167"))


def partition(lo, hi, n):
    lo, hi = I(lo), I(hi)
    nodes = [lo + (hi - lo) * j / n for j in range(n + 1)]
    return [nodes[j].union(nodes[j + 1]) for j in range(n)]


def derivatives():
    count = 0
    for h in partition("-.001", "0", 32):
        u = a + h
        for v in partition("-.0008", ".012", 256):
            q = q0 + v
            formula(u, q, True)
            U, SU = formula(arb_series([u, 1]), arb_series([q]))
            Q, SQ = formula(arb_series([u]), arb_series([q, 1]))
            assert SQ[1] > 2
            assert I(".725") < -SU[1] / SQ[1] < I(".75")
            assert U[1] > I(".10") and abs(Q[1]) < I(".016")
            assert 2 * Q[2] < -I(".59")
            count += 1
    print("First and second derivatives, radial and unmodified cone tests", count)


def adjustment():
    count = 0
    for h in partition("-.001", "0", 256):
        for r in partition(".725", ".75", 16):
            q = q0 + h * r
            d, ty, (xi, margin, charge, mass) = formula(a + h, q, True)
            assert d > I(".0167") and 0 < xi < ty and margin > I(".0001")
            assert charge - mass * ((I(".002") + h * r) / 2).tan() > I(".00001")
            count += 1
    print("Merged contact and strict tilt comparison", count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    derivatives()
    adjustment()
