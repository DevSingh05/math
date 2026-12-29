"""Tie width through cubic order. Place alongside Two.py."""

from Two import I, S, num, root

N = 4


class Jet:
    """Taylor coefficients with outward interval rounding."""

    def __init__(self, *values):
        self.values = [num(x) for x in values] + [num(0)] * (N + 1 - len(values))

    def __getitem__(self, j):
        return self.values[j]

    def __neg__(self):
        return Jet(*(-x for x in self.values))

    def __add__(self, other):
        a = convert(other)
        return Jet(*(self[j] + a[j] for j in range(N + 1)))

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        a = convert(other)
        return Jet(*(sum(self[j] * a[n-j] for j in range(n+1)) for n in range(N+1)))

    __rmul__ = __mul__

    def __truediv__(self, other):
        a = convert(other)
        inv = 1 / a[0]
        coef = []
        for n in range(N + 1):
            coef.append((self[n] - sum(a[j] * coef[n-j] for j in range(1, n+1))) * inv)
        return Jet(*coef)

    def __rtruediv__(self, other):
        return convert(other) / self

    def sqrt(self):
        coef = [root(self[0])]
        inv = 1 / (2 * coef[0])
        for n in range(1, N + 1):
            coef.append((self[n] - sum(coef[j] * coef[n-j] for j in range(1, n))) * inv)
        return Jet(*coef)


def convert(a):
    return a if isinstance(a, Jet) else Jet(a)


def comp(u):
    return (1 - u*u).sqrt()


def angle(u):
    # arcsin(u) with the constant coefficient discarded
    derivative = Jet(*(n*u[n] for n in range(1, N+1))) / comp(u)
    return Jet(0, *(derivative[n-1] * (1/num(n)) for n in range(1, N+1)))


def compare(t, h):
    assert h[0].lo == h[0].hi == 0
    y = 1 / (2*(1-t))
    x = 1-y
    B = 1 / (2*x)
    # Sines of a0, a, m and iota - h.
    a0 = x*comp(y) + y*comp(x)
    sn = h - h*h*h/6
    cs = comp(sn)
    a = a0*cs + comp(a0)*sn
    m = 2*a*comp(a)
    k = y/a
    g = x*cs - comp(x)*sn
    # Full model. Here w = pi - a - v.
    r = comp(g) - k
    assert 0 < r[0].lo
    v = g / (g*g + r*r).sqrt()
    w = a*comp(v) + v*comp(a)
    # Symmetric model. The vector (u,b) joins the left tip to the
    # right lower center, and the unit radius has ordinate -s.
    u = B*(x-k*m)
    b = B*(k*(1+comp(m))-comp(x))
    n = u*u + b*b
    p = (1+n-B*B)/2
    assert u[0].hi < 0 < b[0].lo
    s = (u*(n-p*p).sqrt() - b*p) / n
    assert s[0].lo <= 0 <= s[0].hi
    end = (comp(s)-u)/B
    d = angle(s)/B - angle(x) + angle(end) - angle(k*m) - angle(w) + angle(k*w)
    width = 1/(2*a0)-1/(2*a)
    return d, width


def solve():
    left = 423155856205871720887730
    t = Jet(I(left * (S // 10**24), (left+1) * (S // 10**24)))
    z = Jet(0, 1)
    hh = compare(t, z)[0][2]
    th = compare(t+z, z)[0][2] - hh
    assert hh.hi < 0 < th.lo
    h = Jet(0, th/(-hh))
    for n in (2, 3):
        residual = compare(t+z, h)[0][n+1]
        h += Jet(*([0]*n + [residual*(1/th)]))
    d, width = compare(t+z, h)
    for j in range(N+1):
        assert d[j].lo <= 0 <= d[j].hi
    for j, lo, scale in ((1,137428096337745,15),(2,-1553164046717,12),(3,-4557813992,9)):
        c = width[j]
        print(j, c.lo, c.hi, "/", S)
        assert lo*S < 10**scale*c.lo and 10**scale*c.hi < (lo+1)*S


if __name__ == "__main__":
    solve()
