"""Upper bound for all tilts at large half-gaps after the fourth depth.

Requires FullBarrier.py, python-flint 0.9.0, assertions enabled.
"""

from FullBarrier import A, J, ctx, pi, beta, e0, r0, box, lower, threshold, m

ctx.prec = 144
ctx.cap = 2
e_cut = A(".97") * e0
l_cut = (A("1.205") - beta) / A("1.25")
S0 = pi - 2 * beta + 2 * beta.sin()
slope = 4 * (beta / 2).tan()


def constants():
    assert (2 * (1 - 2 * A(".291"))).sqrt() > A(".91")
    assert A(".261").tan() < A(".268")
    assert A(".55").tan() > A(".61")
    assert 2 * (1 + A(".268") / A(".61")) < A("2.88")
    assert 2 / (1 - A(".268")) < A("2.74")
    assert A(".268") + A(".57") < 1
    assert (A(".268") + A(".57")) * (A("2.88") + A("2.74")) < 5
    assert A(".261") + (2 * A(".2604")).acos() < pi / 2
    assert 2 * (A(".57")).atan() > (2 * A(".2604")).acos()
    assert A(".261") < A(".55") and beta + 2 * A(".261") < pi / 2
    assert 2 * A(".583") < A("1.205")
    assert 2 * A(".261") < beta
    assert beta + A("1.25") * A(".261") < pi / 2
    assert A(".03") < e_cut < A(".10") < l_cut < A(".261")
    assert A("1.32") * ((A(".97") / A(".91")) ** 2 - 1) * e0 + A(".4") * A(".07") * (
        A(".97") / A(".91") - 1
    ) < A(".56") * A(".037")
    print("Angular constants verified")


def parameters(U, part):
    E = U / A(".97") if part <= 1 else e0
    V = A(".55") + A(".33") * U if part <= 2 else A(".583")
    D = beta + A("1.25") * U
    L = A("1.205") if part <= 3 else D
    return threshold(E), lower(E**2, threshold(E)) - A(".002") * U, V, D, L


def B(U, V, D, L, y):
    c = y * D.cos() + D.sin() * (1 + (y * L.cos() + y - 1) / L.sin())
    return (
        pi
        - D
        - L
        + (y + c) * (D / 2).tan()
        + (L / 2).tan()
        + (1 + y - c) * (D / 2 - U).tan()
        + 2 * y * ((U + V).tan() + (L / 2 - V).tan())
    )


def probes(U, part, derivative=False):
    y, target, V, D, L = parameters(U, part)
    positions = [(V, D, L)]
    if part == 0:
        positions += [(A(".25"), D, L), (A(".25"), beta, beta), (U, beta, beta)]
    else:
        positions.append((U, D, L))
    if derivative:
        return [B(U, v, d, l, 1) - B(U, v, d, l, 0) for v, d, l in positions]
    return [target - B(U, v, d, l, y) for v, d, l in positions]


def R(U, v, part):
    # Here u and v are half-angle tangents in the triangle.
    y, target, _, _, _ = parameters(U, part)
    u = U.tan()
    a = (1 - u * v) / (v * (1 + u**2))
    b = v / (1 - u * v)

    def W(t):
        return ((1 - t) / (1 + t)).sqrt()

    Q = y * (
        4 + 2 * u * (a + b) + 2 * (a * W(y * (2 + u * a)) + b * W(y * (2 + u * b)))
    )
    if part <= 1:
        # Divide the difference by U and use tan(U)/U <= 1 + tan²(U)/3.
        E = U / A(".97")
        return (
            2
            - A(".002")
            + (m - slope) * (-A(".07") + A(".39") * E) / A(".97")
            - A("1.32") * E / A(".97")
            - (1 + u**2 / 3) * Q
        )
    return target - S0 - slope * (y - r0) + 2 * U - u * Q


def bisect(x):
    return [box(x.lower(), x.mid()), box(x.mid(), x.upper())]


def test_B(left, right, part):
    # In the fourth endpoint of the first test, use the exact zero at U=0.
    stack = [(0, box(left, right))]
    count = depth = 0
    while stack:
        d, U = stack.pop()
        if all(s < 5 for s in probes(U, part, True)):
            values = probes(U.mid(), part)
            slopes = probes(J([U, 1]), part)
            success = all(
                g + dg[1] * (U - U.mid()) > 0
                or (j == 3 and part == 0 and U.contains(0) and dg[1] > 0)
                for j, (g, dg) in enumerate(zip(values, slopes))
            )
            if success:
                count += 1
                depth = max(depth, d)
                continue
        assert d < 27, (d, U, part)
        for h in bisect(U):
            stack.append((d + 1, h))
    return count, depth


def test_R(left, right, part):
    stack = [(0, box(left, right), box(A(".61"), 1))]
    count = depth = exclusions = 0
    while stack:
        d, U, v = stack.pop()
        if v < parameters(U, part)[2].tan():
            exclusions += 1
            depth = max(depth, d)
            continue
        if d >= 4:
            val = R(U.mid(), v.mid(), part)
            val += R(J([U, 1]), v, part)[1] * (U - U.mid())
            val += R(U, J([v, 1]), part)[1] * (v - v.mid())
            if val > 0:
                count += 1
                depth = max(depth, d)
                continue
        assert d < 50, (d, U, v, part, val)
        split_U = 4 * U.rad() > v.rad()
        for h in bisect(U if split_U else v):
            stack.append((d + 1, h, v) if split_U else (d + 1, U, h))
    return count, exclusions, depth


def run():
    constants()
    sides = [A(0), A(".03"), e_cut, A(".10"), l_cut, A(".261")]
    for i, (a, b) in enumerate(zip(sides, sides[1:])):
        print(i, test_B(a, b, i), test_R(a, b, i))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    run()
