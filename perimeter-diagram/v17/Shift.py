"""Strict comparison at stationary displacements on the sliding chord.

From Two import the closed intervals on the grid of step 10**(-28).
Every endpoint is an integer multiple of this step.
"""

from functools import lru_cache
from Two import S, I, num, low, high, root, C, onehalf, tanhalf
from collections import Counter

levels = [0, 10, 25, 45, 70, 100]


@lru_cache(None)
def angles(E, L):
    # e=sqrt(x), l=sin(a-beta)/x.
    e, l = I(*E), I(*L)
    x = e * e
    y = 1 - x
    si = C(x)
    A = C(l * x)
    d = root(2 - x)
    sa = y * A + l * x * e * d
    ca = high(num(0), e * (d * A - y * l * e))
    b = l * (d - l * e * y / (1 + A)) / sa
    k = high(I(91 * S // 100), 1 - x * e * b)
    k = low(num(1), k)
    lower = high(num(0), 2 * si * A - (1 - 2 * x * x) * l)
    z = root((1 - ca) / 2)
    return x, si, sa, ca, l, A, b, k, lower, z, e * b


def test(E, L, Z):
    x, si, sa, ca, l, A, b, k, lower, z, eb = angles(E, L)
    if lower < eb * (1 + k) * C(z) / (
        root(z * z + x * eb * (1 + k) * C(z) * C(z)) + k * z
    ):
        return "R0"
    # The two sides of the permitted interval for cos(u).
    r = I(max(Z[0], ca.lo))
    R = I(min(Z[1], z.hi))
    if R < r:
        return "outside"
    r = I(r.lo, R.hi)
    s = C(r)
    N = eb * (1 + k)
    V = low(num(1), root(r * r + x * N * s * s))
    # g=sin(gamma)/x, using the cap l when division is unavailable.
    div = V + k * r
    g = low(l, N * s / div) if div.lo > 0 else I(0, l.hi)
    if g < lower:
        return "outside"
    g = high(lower, g)
    g = low(g, l)
    sg = g * x
    cg = C(sg)
    # G stores sin G(u). sf and cf are the sine and cosine of delta_f.
    G = low(num(1), k * s)
    sf = (2 * G * G - 1) * si + 2 * x * G * V
    cf = 2 * G * V * si - (2 * G * G - 1) * x
    sw = low(num(1), sa * r + ca * s)
    cw = high(num(0), sa * s - ca * r)
    vw = low(num(1), root(cw * cw + x * N * sw * sw))
    # Is the derivative positive even at the least possible lower half-gap?
    R1 = (1 + k) * (r / s + tanhalf(sg)) * sw * sw
    if (tanhalf(sg) + sf * (1 / (1 + cf))) * vw * (vw + cw) < R1:
        return "slope"
    # Upper bounds on cos(delta) at q=-h and by a tangent at q=gamma-iota.
    c0 = x + k * s * ((eb - l * l * x / (1 + A)) * s + l * r)
    cp = k * s * g * (V * (1 - 2 * x * x) - 2 * x * si * G) * I(102 * S // 100)
    # The tilt deficit divided by gamma is in [i/100, j/100].
    for i, j in zip(levels, levels[1:]):
        c = I(min(c0.hi, (cf + cp * I(j * S // 100)).hi))
        if c.lo >= S or c.lo < 0:
            return "split"
        v = c / C(c)
        p = C(c) / (1 + c)
        g1 = g * (10000 - 96 * i) / 10000
        ratio = r / s + tanhalf(sg)
        rhs = high(onehalf, onehalf + (onehalf + x) * v * v - 2 * x * v)
        if not g1 * rhs < (2 + p) * cg + ratio * cg / k + eb * x:
            return "split"
    return "curvature"


def verify():
    count = Counter()
    depth = 0
    todo = [(((0, 364 * S // 1000), (S, 2 * S), (0, 708 * S // 1000)), 0)]
    while todo:
        data, d = todo.pop()
        a = test(*data)
        if a != "split":
            count[a] += 1
            depth = max(depth, d)
            continue
        if d > 50:
            raise ArithmeticError(data)
        j = max(range(3), key=lambda i: (data[i][1] - data[i][0]) * (6, 1, 3)[i])
        l, r = data[j]
        mid = (l + r) // 2
        assert l < mid < r
        todo.extend(
            (data[:j] + (h,) + data[j + 1 :], d + 1) for h in ((l, mid), (mid, r))
        )
    assert (
        count == Counter(curvature=1755, R0=995, slope=444, outside=44) and depth == 26
    )
    print(count, depth)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verify()
