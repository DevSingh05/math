"""Exact integer check of the angular separation polynomial.

Use Python 3.10 or newer. Pairs of exponents are ordered as (d,z).
The parameter change is delta=3d/(10(1+d)), sin(c)^2=1/(4(1+z)).
The leading coefficient in d covers delta=3/10.
"""


class Polynomial(dict):
    def __add__(self, other):
        out = Polynomial(self)
        for pair, value in other.items():
            out[pair] = out.get(pair, 0) + value
        return out

    def __sub__(self, other):
        return self + (-1) * other

    def __mul__(self, other):
        if isinstance(other, int):
            return Polynomial({pair: k * other for pair, k in self.items()})
        out = Polynomial()
        for (a, b), m in self.items():
            for (c, d), n in other.items():
                pair = (a + c, b + d)
                out[pair] = out.get(pair, 0) + m * n
        return out

    __rmul__ = __mul__


def verify():
    one = Polynomial({(0, 0): 1})
    d = Polynomial({(1, 0): 1})
    z = Polynomial({(0, 1): 1})
    m = 3 * d
    n = 10 * (one + d)
    p = n - m
    l = one + z
    h = m * l + p * z
    t = (n + m) * (6 * n * l + h)
    u = (n + m) * 6 * n * l + p * h
    c = 2 * u * u
    x = 3 * t * t - c
    # X=x/c, delta=m/n, p in the proof equals p/n.
    f = 4 * l * n * n * (c - x) * (c + x) * (c + x) * (c + x)
    f = f - 9 * x * x * c * ((n * n + p * p) * c + 2 * p * n * x)
    if f.get((0, 0), 0) != 0:
        raise ArithmeticError("The constant term must vanish")
    for (i, j), value in f.items():
        if value < 0 or i > 18 or j > 9:
            raise ArithmeticError((i, j, value))
    count = 0
    for i in range(19):
        for j in range(10):
            if i == j == 0:
                continue
            if f.get((i, j), 0) <= 0:
                raise ArithmeticError((i, j, "missing positive coefficient"))
            count += 1
    print("Degrees 18 and 9, zero constant term, positive coefficients", count)


if __name__ == "__main__":
    verify()
