#!/usr/bin/env python3
"""Finite checks for *Prescribing the full p-primary Tate-Shafarevich group
in cyclic extensions*. Run with Python 3.8 or later, standard library only.

In the detection argument, model E[t] by (Z/t)^2 and the map from inertia
values to downstairs Frobenius values by an integral matrix A. We test the
resulting evaluation on D_d, the mixed-order inverse, and the residual
matrices in "Choosing the ramified places". The matrices are formal data.
No arithmetic realization of these data is assumed or tested. In particular
this program cannot certify the descent, duality or Chebotarev arguments.
"""

from itertools import product
from math import gcd, prod


def vectors(t, orders):
    """D_d inside a product of copies of E[t], with orders = (b_i)."""
    return set(product(*(range(0, t, t // b) for b in orders for _ in range(2))))


def apply(matrix, x, t):
    return tuple(sum(a * b for a, b in zip(row, x)) % t for row in matrix)


def evaluation(p, q, d, orders, units, frobenius, A):
    """Return the rows of f_i A - n_i I acting on inertia coordinates.

    orders contains the top indices e_i. The local character takes the
    values f_i u_i on inertia and w_i on Frobenius. An inactive place
    has trivial target, represented by two zero rows.
    """
    rows = []
    for i, (e, u, w) in enumerate(zip(orders, units, frobenius)):
        f = q // e
        b = d // gcd(d, f)
        assert b == e // gcd(e, q // d)
        if b == 1:
            rows.extend([[0] * len(A)] * 2)
            continue
        n = w * pow(u, -1, b) % b
        assert (f * w - n * f * u) % d == 0
        for j in (2 * i, 2 * i + 1):
            row = [f * a - n * (j == k) for k, a in enumerate(A[j])]
            if f > 1:
                # Every active partial row on D_d[p] is a unit times x_i.
                assert n % p and all((a + n * (j == k)) % p == 0
                                     for k, a in enumerate(row))
            rows.append(row)
    return rows


def check_mixed_inverse():
    """Exhaust the distinct maps in the model with p=2, q=4, e=(4,2).

    Write the inertia tuple as (x,2z) modulo 4. With invertible scalar
    residual full block and odd partial n, all possible effective maps are

        y = (I + 2U)x + 2Vz  mod 4,     w = Wx + z  mod 2.

    U,V,W range independently over ALL binary two-by-two matrices, even
    when arithmetic reciprocity might relate them. A full scalar correction
    has been absorbed in I+2U. The partial diagonal of A contributes zero.
    """
    points = vectors(4, (4, 2))
    binary = tuple(product(range(2), repeat=4))
    maps = 0
    for U, V, W in product(binary, repeat=3):
        a, b, c, d = U
        e, f, g, h = V
        i, j, k, l = W
        A = [[1 + 2*a, 2*b, e, f], [2*c, 1 + 2*d, g, h],
             [i, j, 0, 0], [k, l, 0, 0]]
        rows = evaluation(2, 4, 4, (4, 2), (1, 1), (0, 1), A)
        image = set()
        for point in points:
            value = apply(rows, point, 4)
            image.add(value)
            y0, y1, s0, s1 = value
            # y=x modulo 2. Recover z first, then lift x modulo 4.
            z0 = (s0 // 2 - i*y0 - j*y1) % 2
            z1 = (s1 // 2 - k*y0 - l*y1) % 2
            x0 = (y0 - 2*(a*y0 + b*y1 + e*z0 + f*z1)) % 4
            x1 = (y1 - 2*(c*y0 + d*y1 + g*z0 + h*z1)) % 4
            assert (x0, x1, 2*z0, 2*z1) == point, (U, V, W, point, value)
        assert image == points
        maps += 1
    assert maps == 4096 and len(points) == 64
    print(f"Mixed inverse, q=4, e=(4,2)  {maps} maps x {len(points)} points")


def check_annihilator(t, b):
    """In the determinant pairing, enumerate (b E[t])^perp at one place."""
    quotient_image = tuple(product(range(0, t, b), repeat=2))
    annihilator = {(x, y) for x, y in product(range(t), repeat=2)
                   if all((x*v - y*u) % t == 0 for u, v in quotient_image)}
    assert annihilator == vectors(t, (b,)), (t, b)


def check_towers():
    """Enumerate every point at every degree, for one lift per example."""
    examples = [(2, 4, ()), (2, 8, (4, 2)), (2, 8, (8, 4, 2)),
                (2, 4, (4, 4, 2)), (3, 9, (9, 3))]
    for p, q, orders in examples:
        h = orders.count(q)
        # Full places come first. On their residual coordinates use I
        # for h=1 or exchange the two copies of V for h=2.
        def entry(j, k):
            if max(j, k) < 2 * h:
                base = int(k == (j + 2) % (2 * h))
            else:
                base = int(j == k or j // 2 != k // 2)
            return base + p * (j + 1) * (k + 2)

        indices = range(2 * len(orders))
        A = [[entry(j, k) for k in indices] for j in indices]
        units = [e - 1 for e in orders]
        frobenius = [p if e == q else q - 1 for e in orders]
        degrees = [d for d in range(1, q + 1) if q % d == 0]
        sizes = []
        for t in (q, p*q):
            for b in degrees:
                check_annihilator(t, b)
            top = vectors(t, orders)
            previous = None
            for d in degrees:
                bs = [d // gcd(d, q // e) for e in orders]
                points = vectors(t, bs)
                assert len(points) == prod(bs)**2
                assert points == {tuple((q // d)*a % t for a in x) for x in top}
                if previous is not None:
                    assert previous <= points
                    assert previous == {tuple(p*a % t for a in x) for x in points}
                previous = points
                rows = evaluation(p, q, d, orders, units, frobenius, A)
                assert {apply(rows, x, t) for x in points} == points, (p, q, d, t)
                if t == q:
                    sizes.append(len(points))
        print(f"Tower and annihilators q={q}, e={orders}, t in ({q},{p*q})  "
              f"d={degrees}, |D_d|={sizes}")


def nonsingular(matrix, p):
    """Eliminate over F_p. The empty matrix is invertible."""
    rows = [row[:] for row in matrix]
    for j in range(len(rows)):
        pivot = next((i for i in range(j, len(rows)) if rows[i][j] % p), None)
        if pivot is None:
            return False
        rows[pivot], rows[j] = rows[j], rows[pivot]
        inverse = pow(rows[j][j], -1, p)
        for i in range(j + 1, len(rows)):
            factor = rows[i][j] * inverse % p
            if factor:
                rows[i] = [(x - factor*y) % p for x, y in zip(rows[i], rows[j])]
    return True


def character_tests(p, lambdas, links, reverse=None, expected=True):
    """Test every unit tuple modulo p, including the extra z when h<=1.

    links[i][j] = chi_j(F_i) modulo p. In the crossing case M_01=I
    and reverse is M_10 in row-major order. All coefficients at partial
    places vanish modulo p, so these tests cover every lift of each tuple.
    """
    h = len(lambdas)
    count = 0
    for coeffs in product(range(1, p), repeat=h + (h <= 1)):
        matrix = [[0] * (2*h) for _ in range(2*h)]
        for i in range(h):
            w = sum(a * v for a, v in zip(coeffs, links[i]))
            diagonal = (lambdas[i] - w * pow(coeffs[i], -1, p)) % p
            matrix[2*i][2*i] = matrix[2*i+1][2*i+1] = diagonal
        if reverse is not None:
            matrix[0][2] = matrix[1][3] = 1
            matrix[2][:2], matrix[3][:2] = reverse[:2], reverse[2:]
        assert nonsingular(matrix, p) == expected, (p, coeffs, matrix)
        count += 1
    return count


def check_characters(p):
    """Exhaust both branches for 2<=h<=4 and the exceptional cases."""
    units = range(1, p)
    empty = character_tests(p, (), [])
    single = diagonal = crossed = singular = 0
    for lam, link in product(range(p), repeat=2):
        if (lam == 0) != (link == 0):
            single += character_tests(p, (lam,), [[0, link]])
    for h in range(2, 5):
        zero = [[0] * h for _ in range(h)]
        for scalars in product(units, repeat=h):
            diagonal += character_tests(p, scalars, zero)
        for back in product(units, repeat=h-2):
            links = [row[:] for row in zero]
            for i, v in enumerate(back, start=2):
                links[0][i], links[i][0] = 1, v
            for lam in range(p):
                scalars = (lam,) + (0,) * (h-1)
                for block in product(range(p), repeat=4):
                    a, b, c, d = block
                    if (a*d - b*c) % p:
                        crossed += character_tests(p, scalars, links, block)
                    else:
                        # Negative controls violate the prescribed rank.
                        singular += character_tests(p, scalars, links, block, False)
    # Independent counts for the stated parameter ranges.
    r = p - 1
    gl2 = (p*p - 1) * (p*p - p)
    contexts = p * sum(r**(2*h - 2) for h in range(2, 5))
    assert (empty, single) == (r, 2*r**3)
    assert diagonal == sum(r**(2*h) for h in range(2, 5))
    assert crossed == contexts * gl2 and singular == contexts * (p**4 - gl2)
    print(f"Residual p={p}  h=0: {empty}, h=1: {single}, diagonal: {diagonal}, "
          f"crossed: {crossed}, singular controls: {singular}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    check_mixed_inverse()
    check_towers()
    for prime in (2, 3):
        check_characters(prime)
    print("All finite model checks passed.")
