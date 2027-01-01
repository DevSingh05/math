"""Finite sanity checks for tidal observations, using only exact arithmetic.

Run with Python 3.10 or newer. The checks exercise moment identities,
finite blocks at the threshold, and the two abstract quadratic signals.
They neither test the vacuum field equations nor simulate infinite records.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import prod


def require(ok, *case):
    if not ok:
        raise AssertionError(case)


def value(coefficients, x):
    """Evaluate a polynomial in ascending coefficient order."""
    result = Q(0)
    for a in reversed(coefficients):
        result = result * x + a
    return result


def projection_tests(count):
    # Offsets from an interior node in units of 1/8. Each second row
    # gives inverse standard deviations, so the precisions are squares.
    designs = [
        ((0, 0, 0), (1, 2, 3)),
        ((-1, 0, 1), (2, 1, 2)),
        ((1, 1, 2, 2), (3, 1, 1, 2)),
        ((-4, -1, 0, 2), (1, 3, 1, 4)),
        ((1, 2, 3, 4), (4, 3, 2, 1)),
        ((-3, -2, 0, 1, 3), (1, 2, 1, 1, 2)),
    ]
    for offsets, precisions in designs:
        u = [Q(i, 8) for i in offsets]
        w = [p * p for p in precisions]
        radius = max(map(abs, u))
        for h in range(5):
            v = [x**h for x in u]  # Includes 0**0 = 1 for order zero.
            energy = sum(a * b**2 for a, b in zip(w, v))
            if not energy:
                require(h > 0 and not any(u), offsets, h)
                count["zero energy blocks"] += 1
                continue
            linear = [a * b / energy for a, b in zip(w, v)]
            require(sum(a * b for a, b in zip(linear, v)) == 1, offsets, h)

            # The variance identity only uses independent centered errors
            # with variances 1/w. Enumerate independent symmetric signs
            # with these second moments instead of sampling Gaussian tails.
            errors = [
                sum(a * Q(sign, p) for a, sign, p in zip(linear, signs, precisions))
                for signs in product((-1, 1), repeat=len(u))
            ]
            require(sum(errors) == 0, offsets, h)
            variance = sum(e**2 for e in errors) / len(errors)
            require(variance == 1 / energy, offsets, h, variance)
            count["variance identities"] += 1
            count["sign vectors"] += len(errors)

            # The lower coefficients are the true ones, as in the proof
            # by induction on h. This is a finite check of one projection.
            for b in product((-1, 0, 1), repeat=5):
                residual = [value(b, x) - value(b[:h], x) for x in u]
                estimate = sum(a * r for a, r in zip(linear, residual))
                delta = sum(abs(b[j]) * radius ** (j - h) for j in range(h + 1, 5))
                require(abs(estimate - b[h]) <= delta, offsets, h, b)
                normal = sum(
                    a * z * (r - estimate * z) for a, z, r in zip(w, v, residual)
                )
                require(normal == 0, offsets, h, b)
                count["polynomial projections"] += 1
                if delta == 0:
                    require(estimate == b[h], offsets, h, b)
                    count["exact coefficient cases"] += 1


def threshold_tests(count):
    # t_i - a = (i+1)^(-p), w_i = (i+1)^q. Even powers allow
    # p = 1/2, 1, 3/2, 2, 5/2 without extracting square roots.
    for twice_p, h, q in product(range(1, 6), range(6), range(-3, 27)):
        exponent = q - twice_p * h
        for j in range(6):
            start = 2**j
            block = sum(
                (Q(1, i**twice_p) ** h) * Q(i) ** q
                for i in range(start, 2 * start)
            )
            if exponent == -1:
                require(Q(1, 2) < block <= 1, twice_p, h, q, j)
                count["harmonic boundary blocks"] += 1
            elif exponent < -1:
                require(0 < block <= Q(1, start), twice_p, h, q, j)
                count["summable side blocks"] += 1
            else:
                require(block >= start, twice_p, h, q, j)
                count["divergent side blocks"] += 1

    # The geometric design uses offsets 2^(-i) and precision 2^(i^2).
    for h in range(7):
        for i in range(17):
            cost = Q(1, 2**i) ** (2 * h) * 2 ** (i * i)
            require((cost >= 1) == (i == 0 or i >= 2 * h), i, h)
            count["geometric moments"] += 1

    # At the crossing all jets can vanish. Two abstract flat traces
    # 2^(-1/t) and 2^(-2/t) for t>0, continued by zero on t<=0,
    # give different energies against zero at t=1/i, precision 4^i.
    slow = fast = Q(0)
    for i in range(1, 41):
        slow += 4**i * Q(1, 2**i) ** 2
        fast += 4**i * Q(1, 2 ** (2 * i)) ** 2
        require(slow == i and fast == (1 - Q(1, 4**i)) / 3, i)
        count["flat crossing prefixes"] += 1


def quartic(roots):
    poly = [Q(1)]
    for root in roots:
        out = [Q(0)] * (len(poly) + 1)
        for i, coefficient in enumerate(poly):
            out[i] -= root * coefficient
            out[i + 1] += coefficient
        poly = out
    return poly


def axis(x, y):
    d = 1 + x**2 + y**2
    return (Q(2 * x, d), Q(2 * y, d), Q(1 - x**2 - y**2, d))


def quad(matrix, z):
    return sum(z[i] * matrix[i][j] * z[j] for i in range(3) for j in range(3))


def sharpness_tests(count):
    # These are trace-free quadratic examples, with no assertion of a
    # vacuum realization. The times lie strictly between 0 and 1/100.
    grid = [Q(i, 1000) for i in range(1, 10)]
    axes = [axis(x, y) for x, y in product(range(-2, 3), repeat=2)]
    for t in grid:
        left = ((t**4, 0, Q(1, 2)), (0, t**4, t / 2),
                (Q(1, 2), t / 2, -2 * t**4))
        right = ((0, 0, -(t**2) / 2), (0, 0, -(t**3) / 2),
                 (-(t**2) / 2, -(t**3) / 2, 0))
        for mat in (left, right):
            require(sum(mat[i][i] for i in range(3)) == 0, t)
            require(all(mat[i][j] == mat[j][i] for i, j in product(range(3), repeat=2)), t)
        left_values = [quad(left, z) for z in axes]
        right_values = [quad(right, z) for z in axes]
        for i, z in enumerate(axes):
            A, B = z[0] * z[2], z[1] * z[2]
            L = z[0]**2 + z[1]**2 - 2 * z[2]**2
            require(sum(a * a for a in z) == 1, z)
            require(9 * (A**2 + B**2) == (1 - L) * (2 + L), z)
            for j, w in enumerate(axes):
                coeff = (A, B, w[0] * w[2], w[1] * w[2], L)
                require(any(coeff), z, w)
                require(left_values[i] - right_values[j] == value(coeff, t), z, w, t)
                count["quadratic identities"] += 1

    for roots in combinations_with_replacement(grid, 4):
        coeff = quartic(roots)
        a, b, c, d, lead = coeff
        require(lead == 1, roots)

        # For a first-axis lead L in [-2,-1], (A,B)=L(a,b) obeys the
        # unit-axis identity when (1+9(a²+b²))L²+L-2=0. Check its endpoint
        # signs and the second-axis disk condition for that entire interval.
        def first(L):
            return (1 + 9 * (a*a + b*b)) * L*L + L - 2

        require(first(-2) >= 0 >= first(-1), roots)
        require(4 * (c*c + d*d) <= Q(1, 4), roots)
        count["axis feasibility brackets"] += 1
        if len(set(roots)) == 4:
            count["four distinct prescribed roots"] += 1
        for t in grid:
            gap = value(coeff, t)
            require(gap == prod(t - x for x in roots), roots, t)
            require((gap == 0) == (t in roots), roots, t)
            count["quartic evaluations"] += 1


def main():
    count = Counter()
    projection_tests(count)
    threshold_tests(count)
    sharpness_tests(count)
    for name in sorted(count):
        print(name, count[name])
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
