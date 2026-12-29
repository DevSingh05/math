"""Directed lower bounds on the terminal comparison derivative."""

from Two import I, S, C, add, half, mid, params, sub, root


def lower(t0, t1, f0, f1):
    # f = E(t) - R. The terminal radius E decreases in t.
    s = 1 - I(t0, t1)
    R = I(params(t1)[3].lo - f1, params(t0)[3].hi - f0)
    k = R / s
    b = 1 / (2 * s)
    i = 1 - b
    a = 1 / (2 * R)
    angle = sub(add(i, i), sub(a, b))
    run = C(angle) - k
    assert angle.lo > 0 and run.lo > 0
    ratio = run / angle
    v = 1 / root(1 + ratio * ratio)
    m = add(a, a)
    w = add(a, v)
    h = mid(m, w)
    assert half(a) < v
    assert C(a) * C(v) < a * v

    def K(x):
        c = C(k * x)
        return (1 - k * k) / (c * (c + k * C(x)))

    def dot(x, velocity):
        # Total R derivative of the slope K.
        y = C(k * x)
        return (k * (1 - k * k) * x * velocity - C(x) / s) * (1 / (y * y * y))

    da = -(a / (R * C(a)))
    y = k * v
    c = C(y)
    dv = (v / (s * c) - da) / K(v)
    dh = -(3 * da + dv) * (I(S // 2))
    A = K(a) + K(v)
    dA = dot(a, da) + dot(v, dv)
    first = 4 * (K(h) * dA - dot(h, dh) * A) * (1 / (A * A))

    # theta = a - beta, gamma = G(v)
    u = sub(a, b)
    F = C(u)
    dg = dv + da
    J = c + add(u, y)
    dJ = -y * dg + (F * c - u * y) * (da + dg)
    D = 2 * F * y / J
    second = D * (-u * da * (1 / F) + c * dg * (1 / y) - dJ * (1 / J))
    return (first - second).lo


def verify():
    start = 41 * S // 100
    dt = 132 * S // (10000 * 64)
    df = S // 8000
    assert start + 64 * dt == 4232 * S // 10000 and 8 * df == S // 1000
    bound = min(
        lower(start + i * dt, start + (i + 1) * dt, j * df, (j + 1) * df)
        for i in range(64)
        for j in range(8)
    )
    assert bound > S
    print("Derivative above one on 512 boxes. Lower bound", bound, "/", S)


if __name__ == "__main__":
    verify()
