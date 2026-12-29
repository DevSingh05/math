"""Projections of the tangent triangle. All checks use integer inequalities."""

from math import isqrt
from functools import lru_cache
from fractions import Fraction as F

if not __debug__:
    raise SystemExit("Use assertions")
S = 10**12
piL = 3141592653589
piH = piL + 1


def down(x, y):
    return x * y // S


def up(x, y):
    return (x * y + S - 1) // S


def div(x, y):
    return (x * S + y - 1) // y


def lo(x, y):
    return x * S // y


def arc(x, n):
    return sum((-1) ** k * x ** (2 * k + 1) / (2 * k + 1) for k in range(n))


def basics():
    assert piL < 16 * S * arc(F(1, 5), 12) - 4 * S * arc(F(1, 239), 5)
    assert piH > 16 * S * arc(F(1, 5), 13) - 4 * S * arc(F(1, 239), 4)
    for x in [0, 120000, 200000, 240000, 263556]:
        r = F(x, 10**6)
        m = isqrt((1 - 4 * r * r).numerator * S * S // (1 - 4 * r * r).denominator)
        p = 2 * r / (1 + F(m + 1, S))
        assert 4 * arc(p, 22) + 2 * F(m, S) >= F(points[x], S)
    r = F(263556, 10**6)
    a = F(404995, 10**6)
    assert a * a * (1 - a) < r * r * (1 + a)
    m = isqrt((1 - 4 * r * r).numerator * S * S // (1 - 4 * r * r).denominator)
    assert 4 * arc(2 * r / (1 + F(m, S)), 23) + 2 * F(m + 1, S) < 2 + 2 * a
    rl = F(263555, 10**6)
    al = F(404993, 10**6)
    ml = isqrt((1 - 4 * rl * rl).numerator * S * S // (1 - 4 * rl * rl).denominator)
    assert al * al * (1 - al) > rl * rl * (1 + al)
    assert 4 * arc(2 * rl / (1 + F(ml + 1, S)), 22) + 2 * F(ml, S) > 2 + 2 * al
    assert 2 * (1 + a) * a * (1 - a) / (r * (1 - a - a * a)) > F(59, 10)
    assert (
        (1 - F(557, 1000) ** 2) / (1 + F(557, 1000) ** 2)
        < 2 * r
        < (1 - F(556, 1000) ** 2) / (1 + F(556, 1000) ** 2)
    )
    assert F(828427, 10**6) ** 2 + 4 * F(828427, 10**6) < 4


@lru_cache(None)
def lower_atan(x):
    if x > 2 * S // 5:
        y = div(S - x, S + x)
        assert 0 <= y <= 43 * S // 100
        return piL // 4 - atan_interval(y)[1]
    return atan_interval(x)[0]


def atan_interval(x):
    a = b = l = h = x
    z0 = down(x, x)
    z = up(x, x)
    for i in range(1, 17):
        a, b = down(a, z0), up(b, z)
        if i % 2:
            l -= (b + 2 * i) // (2 * i + 1)
            h -= a // (2 * i + 1)
        else:
            if i < 16:
                l += a // (2 * i + 1)
            h += (b + 2 * i) // (2 * i + 1)
    return l, h


points = {0: 2 * S, 120000: 0, 200000: 0, 240000: 0, 263556: 2809988 * S // 10**6}


def init():
    for x in [120000, 200000, 240000]:
        r = F(x, 10**6)
        m = isqrt((1 - 4 * r * r).numerator * S * S // (1 - 4 * r * r).denominator)
        p = 2 * r / (1 + F(m + 1, S))
        points[x] = int((4 * arc(p, 22) + 2 * F(m, S)) * S)


init()
slabs = [
    (a, b, points[a], points[b]) for a, b in zip(list(points)[:-1], list(points)[1:])
]
slabs.append(
    (
        263556,
        289000,
        2809988 * S // 10**6,
        2809988 * S // 10**6 + (289000 - 263556) * 59 * S // 10**7,
    )
)


def score(I, D, seg):
    a, b, g, h = seg
    return I * 10**6 + a * D < g * 10**6 and I * 10**6 + b * D < h * 10**6


def probe(w, t):
    z = min(S, t * w // 10**6)
    return isqrt((S - z) * 10**8 // (S + z)) * (S // 10000)


def good(l, u, m, v, seg):
    if l > v or m * m + 2 * l * m > S * S:
        return True
    C = div(u + v, S - up(u, v))
    if C < 556 * S // 1000:
        return True
    # lower-case arguments l,u and m,v bound the two half-angle tangents
    A = div(S, l)
    B = div(S, m)
    # Triangle perimeter, simultaneous directions (7), then a single side (6).
    if score(0, 2 * (A + B + C), seg):
        return True
    if l + m + down(l, m) >= S:
        k = div(S + up(l, l), S + l)
        if score(2 * k, 2 * div(S - l, S + l) + up(1171573 * S // 10**6, B + C), seg):
            return True
    if score(2 * div(S, S + m), 2 * (C + up(A + B, div(v, S + v))), seg):
        return True
    # Tilted projection (10).
    for h in [8, 4, 12]:
        p = h * S // 100
        if p * (S + v) > S * (S - v):
            continue
        Kx = lo(S - p, S + p) + lo(S - u + down(p, S + u), S + u - down(p, S - u))
        Ky = lo(S + p, S - p) + lo(S - v - up(p, S + v), S + v + up(p, S - v))
        k = min(Kx, Ky)
        if score(
            k, 2 * C + up(2 * S - down(k, lo(S - up(p, p), S + up(p, p))), A + B), seg
        ):
            return True
    # The three contacts (11), followed by the two widths (12).
    for h in [64, 60, 68, 56, 72, 76]:
        p = h * S // 100
        if p < v:
            continue
        if score(
            piH - 4 * lower_atan(p) + 2 * p,
            2 * (C + div(p - l, S + down(l, p)) + div(p - m, S + down(m, p))),
            seg,
        ):
            return True
    Y = 2 * div(S + div(u, m), S + down(l, l))
    Z = 2 * div(S, S - up(u, v))
    for t in [min(263556, (seg[0] + seg[1]) // 2), 263556]:
        a, b = probe(Y, t), probe(Z, t)
        if up(a, b) + up(u, a + b) > S:
            a = b = isqrt(S * S + u * u) - u
        assert a * b + u * (a + b) <= S * S
        if score(
            piH - 2 * (lower_atan(l) + lower_atan(a) + lower_atan(b)) + a + b,
            up(u + a, Y) + up(u + b, Z),
            seg,
        ):
            return True
    return False


def verify():
    basics()
    for seg in slabs:
        stack = [(S // 20, 2 * S // 5, S // 5, S)]
        leaves = 0
        while stack:
            l, u, m, v = stack.pop()
            if good(l, u, m, v, seg):
                leaves += 1
                continue
            assert max(u - l, v - m) > 2, (l, u, m, v, seg)
            if u - l >= v - m:
                j = (l + u) // 2
                stack.extend([(l, j, m, v), (j, u, m, v)])
            else:
                j = (m + v) // 2
                stack.extend([(l, u, m, j), (l, u, j, v)])
        print("slab", seg[:2], "leaves", leaves)


if __name__ == "__main__":
    verify()
