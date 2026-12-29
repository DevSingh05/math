"""Slope control at a disappearing unit arc."""

from Two import I, S, C, root, num, low


def test(u, A):
    x = u * u
    y = 1 - x
    B = root(2 - x)
    b = C(x * A)
    s = y * b + x * u * A * B
    c = B * b - u * y * A
    if not num(0) < c:
        return False
    # Exclusion from g(a) <= L
    k = low(num(1), y / s)
    z = root((1 + u * c) / 2)
    cz = root((1 - u * c) / 2)
    eta = B * A - u * y * A * A / (1 + b)
    l = u * eta * (s + y) * z
    r = s * s * (2 * C(x) * b - (1 - 2 * x * x) * A) * (C(k * z) + k * cz)
    if r < l:
        return "outside"
    if not 2 * x * A * A < 1:
        return False
    # Lower angular bound and logarithmic slope
    if not num(1) < 2 * c * s * b - (1 - 2 * x * c * c) * u * A:
        return False
    if not u * A * A * (1 + u * c) < 2 * c * s * s * B * B:
        return False
    # sin(delta) lower bound.
    d = x + 2 * u * y * c * A
    if not d < 1:
        return False
    M = low(num(1), C(d) * (1 + d))
    J = y * s * (2 - u * A / (s * B)) / A
    F = J * (1 - d * d) - x
    H = J * M - 1
    if num(0) < F and num(0) < F + H and num(0) < 2 * F + 5 * u * H:
        return "valid"
    return False


def verify():
    stack = [(0, S * 364 // 1000, S, 2 * S, 0)]
    cnt = {"valid": 0, "outside": 0}
    depth = 0
    while stack:
        u, v, a, b, j = stack.pop()
        w = test(I(u, v), I(a, b))
        if w:
            depth = max(depth, j)
            cnt[w] += 1
            continue
        assert j < 40, (u, v, a, b)
        if 4 * (v - u) > b - a:
            l = (u + v) // 2
            stack.extend(((u, l, a, b, j + 1), (l, v, a, b, j + 1)))
        else:
            l = (a + b) // 2
            stack.extend(((u, v, a, l, j + 1), (u, v, l, b, j + 1)))
    print(cnt, depth)


if __name__ == "__main__":
    verify()
