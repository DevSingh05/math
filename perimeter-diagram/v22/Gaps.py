"""Outward rational bounds for the clipped interval.

All geometric arguments are scaled by N. A lower-case endpoint is
the left end of a closed interval and its capital is the right end.
No floating-point values enter the tests.
"""

from math import isqrt, comb
from functools import lru_cache

N = 10**9
J = isqrt(N * N // 3)


def up(a, b):
    if b <= 0:
        raise ArithmeticError("Denominator")
    return (a + b - 1) // b


def mul(x, y):
    return x * y // N


def hi(x, y):
    return up(x * y, N)


def rat(x, y):
    return (x * N) // y


def div(x, y):
    return up(x * N, y)


def c(x):
    return isqrt(N * N - x * x)


def sq(x):
    return isqrt(x * N)


def approx(x):
    # Lower bound on arcsin(x) - x.
    v = mul(x, x)
    h = 0
    for a in co:
        h = mul(h + a, v)
    return mul(x, h)


co = [N * comb(2 * i, i) // (4**i * (2 * i + 1)) for i in range(11, 0, -1)]


@lru_cache(None)
def asindiff(p, S):
    # Upper bound on the required total loss, including the tail.
    z = mul(p, p)
    v = hi(S, S)
    f = v
    y = N
    h = 0
    for a in reversed(co):
        y = mul(y, z)
        h += hi(hi(a + 1, N - y), f)
        f = hi(f, v)
    return 6 * hi(S, h + div(f, N - v))


@lru_cache(None)
def radius(s, P):
    return c(s) + 1 + up(P * s * s, N * (N + c(hi(P, s)))) - J


@lru_cache(10000)
def slope(p, S):
    # Upper bound on the second derivative at sine S.
    X = c(S)
    Y = c(hi(p, S))
    return div(
        hi(hi(S, N - p), N + hi(X + 1, c(mul(p, S)) + 1) + hi(p, hi(S, S))),
        mul(N - hi(p, hi(S, S)), Y + mul(p, X)),
    )


@lru_cache(None)
def coeff(p, S):
    # Upper bound on A(c) at sine S.
    X = c(S)
    Y = c(hi(p, S))
    return div(hi(N + p, S), N + mul(X, Y) + mul(p, mul(S, S)))


def width(p, r, w):
    # Width from the two disk constraints at the other normals.
    h = mul(N - hi(p, r), w)
    b = hi(r, 2 * N - mul(p, r))
    lo = mul(r, 2 * N - hi(p, r))
    return min(
        N, r + div(hi(b, N - w), h + isqrt(h * h + mul(p, lo) * (N - w) ** 2 // N))
    )


def loss(d):
    return mul(mul(d, sq(2 * d)), N + 3 * d // 20 + 9 * d * d // (224 * N)) // 3


def gap(t, y, z):
    return 2 * (t + approx(t)) - up(t * (y + z), c(t))


def second(t, w):
    # Numerator and denominator for N times the middle weight.
    a = N - 2 * w
    return (a * N**3, 2 * a * N * N + 4 * w * t * t)


def cost(p, A, S1, W):
    def Q(j):
        return slope(p, min(3 * N // 4, hi(S1, N + up(j * (3 * W - N), 3))))

    return up(3 * A * (9 * Q(0) + 10 * Q(1) + 6 * Q(2) + 2 * Q(3)), 18 * N)


def full():
    # Verify the uniform Taylor bound at full scale.
    worst = 0
    for i in range(64):
        value = cost(i * N // 64, coeff((i + 1) * N // 64, N // 2), N // 2, N // 2)
        worst = max(worst, value)
    if 4 * worst >= 3 * sq(3 * N):
        raise ArithmeticError(worst)
    print("Full scale, largest upper numerator", worst, "denominator", N)


def passes(p, P, s, S, t, T, w, W):
    # t = sin(x/2), w = largest weight. Clip by the chord and ordering tests.
    r = radius(s, P)
    min_t = c(div(2 * N - p, 2 * (N - hi(p, r)))) if p else 0
    t = max(t, min_t)
    if t > T:
        return "x"
    w = max(w, rat(N, 2 * (N + T)))
    W = min(W, N - N**3 // (2 * (N * N - t * t)))
    if w > W:
        return "w"
    z = width(p, r, w)
    H = asindiff(p, S)
    fz = loss(N - z)
    if 2 * fz > H:
        return "one"
    upper = min(W, up(*second(t, w)))
    if upper < (N - W) // 2:
        return "w2"
    lo = second(T, W)
    lower = max((N - W) // 2, lo[0] // lo[1])
    y = width(p, r, lower)
    if fz + loss(N - y) + min(gap(t, y, z), gap(T, y, z)) > H:
        return "two"

    A = coeff(P, S)
    Z = div(c(mul(p, S)) + 1 - c(S), mul(N + p, S))
    zz = hi(Z, Z)

    # Upper sine at an angular test point for scale m.
    def capsin(weight, m):
        f = hi(3 * weight, m)
        prod = hi(f, S)
        return min(hi(max(f, N), S), hi(prod, N + zz))

    def ok(m):
        a = capsin(W, m)
        b = hi(P, capsin(upper, m))
        return hi(P, a) < t and a * a + b * b + up(
            2 * a * b * (N * N - 2 * t * t), N * N
        ) < 4 * t * t * (N * N - t * t) // (N * N)

    if ok(N):
        return "full"
    # lower estimate of W variance
    var = (max(0, 3 * w - N) ** 2 // 6 + max(0, 2 * lower + w - N) ** 2 // 2) // N
    if not var:
        return False
    # Only a scale passing the angular test is used.
    L = 0
    R = N
    for _ in range(9):
        m = (L + R) // 2
        if ok(m):
            L = m
        else:
            R = m
    m = L
    if not m:
        return False
    penalty = (
        3 * sq(3 * N) // 4 + mul(sq(3 * N), mul(2 * N - 3 * W, 2 * N - 3 * W)) // 8
    )
    S1 = min(S, div(2 * hi(m, A), N + p))
    first = hi(A, slope(p, S))
    cost2 = cost(p, hi(m, A), S1, W)
    if 3 * first * (N - m) ** 2 < 2 * m * var * (penalty - cost2):
        return "cut"
    return False


def check():
    from collections import Counter

    counter = Counter()
    maxd = 0
    stack = [((0, 7 * N // 10, 19 * N // 100, N // 2, 0, N // 2, N // 3, N // 2), 0)]
    while stack:
        data, d = stack.pop()
        k = passes(*data)
        if k:
            counter[k] += 1
            maxd = max(d, maxd)
            continue
        if d >= 74:
            raise ArithmeticError((data, d, counter))
        j = (
            max(
                range(4),
                key=lambda j: (data[2 * j + 1] - data[2 * j]) * (2, 4, 4, 8)[j],
            )
            * 2
        )
        m = (data[j] + data[j + 1]) // 2
        if not data[j] < m < data[j + 1]:
            raise ArithmeticError(data)
        stack.append((data[:j] + (m,) + data[j + 1 :], d + 1))
        stack.append((data[: j + 1] + (m,) + data[j + 2 :], d + 1))
    print("Passed", counter, maxd)


if __name__ == "__main__":
    full()
    check()
