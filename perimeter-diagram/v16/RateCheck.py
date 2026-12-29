"""The slope at the one-unit radius as depth varies.

Run with assertions enabled and python-flint 0.9.0.
"""

from flint import arb, arb_series, ctx

ctx.cap = 3
ctx.prec = 160


def coeff(e):
    x = e * e
    y = 1 - x
    A = (1 - x * x).sqrt()
    C = (2 - x).sqrt()
    H1 = A * C - e * y
    H = e * H1
    P = y * A + e * C * x
    D1 = C * (1 - 2 * x * x) - 2 * e * y * A
    Z = (1 - 4 * x * x * H * H).sqrt()
    U1 = D1 * Z + 2 * e * H * (y + 2 * x * H)
    U = e * U1
    V = Z * (y + 2 * x * H) - 2 * x * H * e * D1
    J = 2 * (A * Z - (1 - 2 * x * x) * H)
    M = 4 * H1 * V * C / ((y + 4 * x * H) * J)
    u = A / (1 + x)
    v = e * (1 + x / (1 + A)) / (1 + x)
    # Section 34 gives phi = Psi/e in regular form.
    phi = (
        e * x / (1 + A)
        - A * H1 / P
        + A * (C * (1 + u) - y * v) / (e * C + y * u)
        - e * M / (2 - x * M)
    )
    return 2 * phi * (1 + U) * (y + 2 * x * H * (1 - U)) / (y * U1 * (y + 4 * x * H))


def verify():
    for j in range(294):
        e = (arb(j) / 1000).union(arb(j + 1) / 1000)
        w = coeff(arb_series([e, 1]))
        b = 2 * w[2]
        c = e * (1 - e * e) * b - (1 + 3 * e * e) * w[1]
        assert b < 0 and c > 0, (j, b, c)
    print("Both curvature signs passed on 294 intervals.")
    for lo in (".490707758897721815419979", ".496471981302756540772351"):
        t = arb(lo).union(arb(lo) + arb("1e-24"))
        e = ((1 - 2 * t) / (2 - 2 * t)).sqrt()
        print("Rate", coeff(e).str(24))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verify()
