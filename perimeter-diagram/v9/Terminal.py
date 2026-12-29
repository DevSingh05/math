"""Exact terminal-depth polynomial and its isolated zero. Requires SymPy."""

import sympy as sy

A, C, x, t, u = sy.symbols("A C x t u")
y = 1 - x
S = y * A + x * C
H = A * C - x * y
P = S * (C + S) - x * (1 + x)
Q = y * (1 - 2 * H**2) * (C + S)
N = 1 - 4 * y**2 * H**2
T = (
    16 * t**10
    + 32 * t**9
    - 336 * t**8
    + 432 * t**7
    + 552 * t**6
    - 1708 * t**5
    + 1502 * t**4
    - 540 * t**3
    + 29 * t**2
    + 28 * t
    - 5
)


def reduce_squares(poly):
    rem = sy.rem(poly, A**2 + x**2 - 1, A)
    return sy.rem(rem, C**2 + y**2 - 1, C).expand()


first = reduce_squares(Q**2 - N * P**2)
norm = reduce_squares(first * first.subs(A, -A))
factor = 4 * x**2 * y**4 * (1 + x)**2
quotient = sy.exquo(norm, factor, x)
test = 16 * (1 - t) ** 10 * quotient.subs(x, (1 - 2 * t) / (2 - 2 * t))
assert sy.cancel(test - T) == 0
print("Terminal polynomial identity verified")

for a, b, length in [(0, 40, 11), (40, 42, 11), (42, 50, 1)]:
    mapped = T.subs(t, (a + b * u) / (100 * (1 + u)))
    coeff = sy.Poly(sy.cancel(mapped * (1 + u) ** 10), u).all_coeffs()
    signs = [sy.sign(v) for v in reversed(coeff)]
    assert signs == [-1] * length + [1] * (11 - length)
    print(a, b, signs)

left = sy.Rational("0.423155856205871720887730")
right = sy.Rational("0.423155856205871720887731")
assert T.subs(t, left) < 0 < T.subs(t, right)
print("Terminal depth bracket verified")
