"""Exact proof of the cubic cone inequality in ConeEnergy.md, no dependencies."""

from math import isqrt

# Tuples are coefficients in 1,a,a^2.  Numbers in an interval are enclosed
# by its integral endpoints divided by DEN.
DEN = 10**10
A_LO = 6823278038
assert A_LO**3 + A_LO * DEN**2 < DEN**3 < (A_LO + 1) ** 3 + (A_LO + 1) * DEN**2
A = A_LO, A_LO + 1
ZERO = 0, 0
ONE = DEN, DEN


def neg(x):
    return -x[1], -x[0]


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def sub(x, y):
    return add(x, neg(y))


def scale(x, n):
    return (n * x[0], n * x[1]) if n >= 0 else (n * x[1], n * x[0])


def mul(x, y):
    p = tuple(i * j for i in x for j in y)
    return min(p) // DEN, -((-max(p)) // DEN)


def div(x, y):
    assert y[0] * y[1] > 0
    return (
        min(i * DEN // j for i in x for j in y),
        max(-((-i * DEN) // j) for i in x for j in y),
    )


def ints(x):
    return range(-((-x[0]) // DEN), x[1] // DEN + 1)


def sq_lower(x):
    return max(x[0], -x[1], 0) ** 2


def cmul(x, y):
    r, i = x
    u, v = y
    return sub(mul(r, u), mul(i, v)), add(mul(r, v), mul(i, u))


def det(x, y):
    return sub(mul(x[0], y[1]), mul(x[1], y[0]))


def value(w, t):
    z = ZERO, ZERO
    for k in reversed(w):
        r, i = cmul(z, t)
        z = add(r, scale(ONE, k)), i
    return z


def times_a(w):
    x, y, z = w
    return z, x - z, y


def price(w):
    x, y, z = w
    return 100 * x + 73 * y + 39 * z


def lin(v, n):
    out = ZERO
    for x, j in zip(v, n):
        out = add(out, scale(x, j))
    return out


def main():
    # a and lambda solve z^3+z=1, with lambda in the upper half-plane.
    imag = (
        isqrt(4 * DEN**2 + 3 * A_LO**2) // 2,
        isqrt(4 * DEN**2 + 3 * (A_LO + 1) ** 2) // 2 + 1,
    )
    lam = (-(A_LO + 1 + 1) // 2, -A_LO // 2), imag
    conj = lam[0], neg(imag)
    # The integral basis b, c, d has coordinates m,n,r in the proof.
    b, c, d = (1, -1, 0), (5, -8, 1), (-2, 3, 0)
    basis = [b, c, d]
    all_six = basis + [times_a(x) for x in basis]
    w = [value(x, (A, ZERO))[0] for x in all_six]
    z = [value(x, lam) for x in basis]
    z += [cmul(x, conj) for x in z[:]]
    pr = [price(x) for x in all_six]

    # 1150*t-59*Re(z)-11*Im(z)-1000*L(t) >= 0.
    gap = [
        sub(sub(sub(scale(t, 1150), scale(r, 59)), scale(i, 11)), scale(ONE, 10 * p))
        for t, (r, i), p in zip(w, z, pr)
    ]
    for h in (2, 5):
        assert w[h][0] > 0 and gap[h][0] > 0
        for j in (h - 2, h - 1):
            assert sub(mul(gap[j], w[h]), mul(gap[h], w[j]))[0] > 0

    # Tilt physical mass to cancel the two signed coordinates.
    determinant = det(z[2], z[5])
    x = div(det((neg(w[2]), z[2][1]), (neg(w[5]), z[5][1])), determinant)
    y = div(det((z[2][0], neg(w[2])), (z[5][0], neg(w[5]))), determinant)
    assert (max(map(abs, x)) + max(map(abs, y))) * 1000 < 14 * DEN
    costs = 33, 14, 23, 6
    for j, k in zip((0, 1, 3, 4), costs):
        t = add(w[j], add(mul(z[j][0], x), mul(z[j][1], y)))
        assert t[0] * 100 > k * DEN

    # Two variables are bounded by solving for Re(z),Im(z) in a square.
    re, im = zip(*z)
    box = (-17 * DEN // 10, 17 * DEN // 10)
    total = states = 0
    close = []
    for m in range(173 // 33 + 1):
        for n in range((172 - 33 * m) // 14 + 1):
            for u in range((172 - 33 * m - 14 * n) // 23 + 1):
                for v in range((172 - 33 * m - 14 * n - 23 * u) // 6 + 1):
                    states += 1
                    base = m, n, 0, u, v, 0
                    target = sub(box, lin(re, base)), sub(box, lin(im, base))
                    rs = ints(div(det(target, z[5]), determinant))
                    ss = ints(div(det(z[2], target), determinant))
                    for r in rs:
                        for s in ss:
                            t = m, n, r, u, v, s
                            a1, a2 = lin(w[:3], t[:3]), lin(w[3:], t[3:])
                            if a1[1] < 0 or a2[1] < 0:
                                continue
                            total += 1
                            real, imag = lin(re, t), lin(im, t)
                            lhs = 18 * sq_lower(add(a1, a2)) + 7 * (
                                sq_lower(real) + sq_lower(imag)
                            )
                            rhs = sum(i * j for i, j in zip(pr, t))
                            if 4 * lhs <= DEN**2 * rhs:
                                close.append(t)
    expected = {(0, 0, 0, 0, 0, 0), (3, 0, 1, 0, 0, 0), (0, 0, 0, 4, 1, 4)}
    assert states == 1256 and total == 954
    assert set(close) == expected, close
    print(states, "nonnegative quadruples,", total, "sextuples after interval bounds")
    print("Only possible equality cases:", close)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
