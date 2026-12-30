"""Comparison below the crossing for depths above the fourth opening.

The angle and width arguments use radians. Requires python-flint 0.9.0.
"""

from flint import arb as A, arb_series as J, ctx

ctx.prec = 144
ctx.cap = 2
pi = A.pi()


def radius(a):
    return a * ((1 - a) / (1 + a)).sqrt()


a0 = A(".4049935742533660012").union(A(".4049935742533660013"))
r0 = radius(a0)  # The exact transition in the limiting perimeter diagram.
m = 2 / (((1 - a0) / (1 + a0)).sqrt() * (1 - a0 / (1 - a0**2)))
beta = (2 * r0).acos()
e0 = A(".084")


def lower(x, y):
    return 2 + 2 * a0 + m * (y - r0) - A("1.32") * x


def threshold(e):
    return r0 - A(".07") * e + A(".39") * e**2


def base(x, p):
    i = x.asin()
    z = (pi - p) / 2
    L = p + z - 2 * i
    a = (p + z - i).sin() * (L.cos() + (p - z).cos())
    D = (L.sin() ** 2 + 2 * x * a).sqrt()
    y = a / (D * (D + L.sin()))
    return y, z


def residual(x, p):
    y, z = base(x, p)
    k = 1 - 2 * x * y
    g = 4 * y * (1 - x * y) * z.sin() / ((1 - (k * z.sin()) ** 2).sqrt() + k * z.cos())
    return 2 + g - lower(x, y)


def box(a, b):
    return A(a).union(A(b))


def order():
    def eq(a):
        b = (2 * radius(a)).acos()
        return 2 + 2 * a - (pi - 2 * b + 2 * b.sin())

    assert eq(a0.lower()) < 0 < eq(a0.upper())
    assert A(".263555") < r0 < A(".263556")
    assert A("5.96") < m < A("5.97")
    assert 2 * A(".291") * A("1.31").tan() < A("2.2")
    assert A(".49647198") > (A(".5") - e0**2) / (1 - e0**2)
    assert 1 - 2 * e0**2 * A(".291") > A(".9958")
    assert threshold(e0) > A(".2604")
    assert 2 * A(".39") * e0 < A(".07")
    assert (2 * (1 - 2 * A(".26475"))).sqrt() > A(".97")
    assert pi / 2 - A("1.31") < A(".261")
    assert (1 - e0**2).asin() > A("1.31")
    assert (3 * A("1.31") - pi) / 2 < A(".5")
    k = A(".9958")
    r = A("1.31")
    assert k * r.cos() / (1 - (k * r.sin()) ** 2).sqrt() > A(".5")
    P = A("1.18")
    z = (pi - P) / 2
    g = (k * z.sin()).asin()
    d = pi / 2 - P + (k * P.sin()).asin()
    a = (z.tan() - (2 * z - P).tan()) / (P - z)
    b = (P.tan() - (pi / 3).tan()) / (P - pi / 3)
    assert 2 * z > P and 2 * g > pi / 2 and d > P
    assert d.sin() * ((d / 2).tan() + (g - d / 2).tan()) + 2 * a / b > 2
    for j in range(128):
        x = box(j, j + 1) * e0**2 / 128
        assert A(".2604") > base(x, A("1.18"))[0]
        assert base(x, pi / 3)[0] < A(".291")
    print("Angle range, first gap, scaling checked")


def plane():
    n = d = derivative = 0
    stack = [(0, box(0, e0**2), box(pi / 3, A("1.18")))]
    while stack:
        i, x, p = stack.pop()
        if i >= 5:
            if p > A("1.125") and residual(J([box(0, x.upper()), 1]), p)[1] > 0:
                derivative += 1
                n += 1
                d = max(d, i)
                continue
            f = residual(x.mid(), p.mid())
            f += (x - x.mid()) * residual(J([x, 1]), p)[1]
            f += (p - p.mid()) * residual(x, J([p, 1]))[1]
            if f > 0:
                n += 1
                d = max(d, i)
                continue
        assert i < 42, (i, x, p, f)
        X = 3 * x.rad() > p.rad()
        a = x if X else p
        for h in [box(a.lower(), a.mid()), box(a.mid(), a.upper())]:
            stack.append((i + 1, h, p) if X else (i + 1, x, h))
    print("Plane:", n, "leaves, depth", d, "from the limit", derivative)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    order()
    plane()
