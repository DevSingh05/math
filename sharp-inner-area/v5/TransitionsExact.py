"""Check the two transition strips with the fixed-point arithmetic of Zones.py."""

from Zones import I, F, verify


def point(n):
    return I(n * F, n * F)


def lift(b):
    return b if isinstance(b, Dual) else Dual(point(b))


class Dual:
    def __init__(self, x, y=0):
        self.x = x
        self.y = y if isinstance(y, I) else point(y)

    def __neg__(self):
        return Dual(-self.x, -self.y)

    def __add__(self, b):
        b = lift(b)
        return Dual(self.x + b.x, self.y + b.y)

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        b = lift(b)
        return Dual(self.x * b.x, self.y * b.x + self.x * b.y)

    __rmul__ = __mul__

    def inv(self):
        z = self.x.inv()
        return Dual(z, -self.y * z * z)

    def sqrt(self):
        z = self.x.sqrt()
        return Dual(z, self.y * (2 * z).inv())


def check(i, j, endpoint, var):
    U = F // 100000
    R = Dual(I(i * U, (i + 1) * U), int(var == "R"))
    s = 1 - Dual(I(j * U, (j + 10) * U), int(var == "t"))
    f = Dual(I(F // 2, F // 2))
    p = (R * R - f * f).sqrt()
    ca = p * R.inv()
    sa2 = ((1 - ca) * f).sqrt()
    ca2 = ((1 + ca) * f).sqrt()
    z2 = ca2 * (1 - 2 * ca) if endpoint else lift(0)
    if var == "h":
        # z2 = sin(h/2) and h varies independently of R at the endpoint.
        z2.y = ((point(1) - z2.x * z2.x).sqrt()) * f.x
    w2 = (1 - z2 * z2).sqrt()
    z, w = 2 * z2 * w2, 1 - 2 * z2 * z2
    b, c = sa2 * w2 + ca2 * z2, ca2 * w2 - sa2 * z2
    X = (s * s - c * c * R * R).sqrt() - b * R
    x, y = X * (b * w + c * z), X * (c * w - b * z)
    v = -2 * z * X * (f * b + p * c)
    u = p - (s * s - (v - f) * (v - f)).sqrt()
    q = s - f
    d = s - f * f + v
    G = (x - u) * (x - u) + (y - v) * (y - v) - 4 * q * q + v * v * d.inv()
    return G.y


if __name__ == "__main__":
    for left, endpoint in [(56760, False), (56820, True)]:
        for var in ("Rth" if endpoint else "Rt"):
            results = [
                check(i, j, endpoint, var)
                for i in range(left, left + 10)
                for j in range(23109, 23600, 10)
            ]
            lo, hi = min(z.l for z in results), max(z.r for z in results)
            print(left, var, len(results), lo, hi, "scale", F)
            if var == "R":
                assert hi < -(28 * F // 10)
            if var == "t":
                assert max(-lo, hi) < 4 * F // 10
            if var == "h":
                assert hi < -2 * F // 1000
    verify(-1, 56820, 56830, 23262, 23600)
