"""Rational check of the two-width bound for a short separation.

Run with Python 3.10 or newer. Integers use denominator N except
for the internal products, which are cleared of denominators.
"""

from math import isqrt

N = 10**9
J = isqrt(N * N // 3)


def capped(radius, gap, ratio, sign):
    # An upper bound for min(1, 2r(1+A)/(1 +/- ratio)).
    a = isqrt(N * N * (gap * gap + ratio * ratio) // (N * N + gap * gap)) + 1
    return min(N, (2 * radius * (N + a) + N + sign * ratio - 1) // (N + sign * ratio))


def passes(lo, hi):
    t, g, p = lo
    T, G, P = hi
    G = min(G, (3 * T + 1) // 2)
    if g > G:
        return True
    radius = (N * (N * N - t * t) + N * N + t * t - 1) // (N * N + t * t) - J
    a = capped(radius, G, P, -1)
    b = capped(radius, G, p, 1)
    x = N - a
    y = N - b

    def loss(z):
        return z * isqrt(2 * z * N) * N

    def saved(h):
        return 3 * N * h * (x + y) - 2 * h**3

    return max(2 * loss(y), loss(x) + loss(y) + min(saved(g), saved(G))) > 24 * T**3


def verify():
    # Inclusive boxes. Split the longest dimension after weighting.
    stack = [((0, 0, 0), (268 * N // 1000, 402 * N // 1000, (N + 2) // 3), 0)]
    count = depth = 0
    while stack:
        lo, hi, k = stack.pop()
        if passes(lo, hi):
            count += 1
            depth = max(depth, k)
            continue
        i = max(range(3), key=lambda i: (hi[i] - lo[i]) * (3, 2, 1)[i])
        m = (hi[i] + lo[i]) // 2
        if not lo[i] < m < hi[i]:
            raise ArithmeticError((lo, hi))
        stack.append((lo, hi[:i] + (m,) + hi[i + 1 :], k + 1))
        stack.append((lo[:i] + (m,) + lo[i + 1 :], hi, k + 1))
    print("Boxes", count, "maximum depth", depth)


if __name__ == "__main__":
    verify()
