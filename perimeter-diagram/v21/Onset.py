"""Sign of the obstruction at the first one-unit contact radius."""

from Two import I, S, C, num, root


class Jet:
    """Value and first derivative on a closed interval."""

    def __init__(self, v, d=0):
        self.v = num(v)
        self.d = num(d)

    def __add__(self, a):
        a = convert(a)
        return Jet(self.v + a.v, self.d + a.d)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.v, -self.d)

    def __sub__(self, a):
        return self + (-a)

    def __rsub__(self, a):
        return -self + a

    def __mul__(self, a):
        a = convert(a)
        return Jet(self.v * a.v, self.v * a.d + a.v * self.d)

    __rmul__ = __mul__

    def __truediv__(self, a):
        a = convert(a)
        v = self.v * (1 / a.v)
        return Jet(v, (self.d - v * a.d) * (1 / a.v))

    def sqrt(self):
        t = root(self.v)
        return Jet(t, self.d * (1 / (2 * t)))


def convert(a):
    return a if isinstance(a, Jet) else Jet(a)


def scaled(e):
    x = e * e
    y = 1 - x
    A = (1 - x * x).sqrt()
    b = (2 - x).sqrt()
    H1 = A * b - e * y
    H = e * H1
    P = y * A + x * e * b
    D = e * (b * (1 - 2 * x * x) - 2 * e * y * A)
    Z = (1 - 4 * x * x * H * H).sqrt()
    V = Z * (y + 2 * x * H) - 2 * x * H * D
    alpha = 2 * (A * Z - (1 - 2 * x * x) * H)
    ratio = 4 * H1 * V * b / ((y + 4 * x * H) * alpha)
    u = A / (1 + x)
    w = e * (1 + x / (1 + A)) / (1 + x)
    return (
        e * x / (1 + A)
        - A * H1 / P
        + A * (b * (1 + u) - y * w) / (e * b + y * u)
        - e * ratio / (2 - x * ratio)
    )


def at(n):
    t = I(n * (S // 10**24))
    x = (1 - 2 * t) / (2 * (1 - t))
    return scaled(Jet(root(x))).v


def check():
    assert root(num(4703) / 54703) < I(294 * S // 1000)
    for i in range(294):
        e = I(i * S // 1000, (i + 1) * S // 1000)
        f = scaled(Jet(e, 1))
        if i < 285:
            assert num(0) < f.v, (i, f.v.lo)
        else:
            assert f.d < num(0), (i, f.d.hi)
    n = 452972805653380122398878
    assert at(n) < num(0) < at(n + 1)
    print("Unique threshold in 294 intervals, bracket numerators", n, n + 1)


if __name__ == "__main__":
    check()
