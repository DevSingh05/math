"""Check the four-arc expansion in Section 19 by exact truncated series."""

from sympy import symbols, Rational as R, expand, Poly, factor

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

k, h, e = symbols("k h e")


def p(a, n=4):
    return sum(c * e**j for (j,), c in Poly(expand(a), e).terms() if j <= n)


def sin(x):
    return p(x - x**3 / 6)


def cos(x):
    return p(1 - x**2 / 2 + x**4 / 24)


def sqrt1(x):
    return p(1 + x / 2 - x**2 / 8 + x**3 / 16 - 5 * x**4 / 128)


def asin(x):
    return p(x + x**3 / 6)


s = sqrt1(-2 * k * e)
B = 4 * e**2 - 8 * e**4  # Series for 1/B
# gamma=arctan 2es sqrt(1+e²s²)
z = p(2 * e * s * sqrt1(p(e**2 * s**2)))
gamma = p(z - z**3 / 3)
assert (
    expand(
        gamma - 2 * e + 2 * k * e**2 + (k**2 + R(5, 3)) * e**3 + (k**3 - 5 * k) * e**4
    )
    == 0
)


def G(u):
    # -u sin γ +v cos γ -ke +η(u²+v²−k²e²)/[2(1-rη)]=0.
    v = 0
    for i in range(3):
        v = p(
            k * e
            + u * sin(gamma)
            + v * (1 - cos(gamma))
            - B * (u * u + v * v - k * k * e * e) / 2
        )
    return v


ux = p(k * e - B * (k * e) ** 2 / 2)
vx = G(ux)
uu = ux - 1
for g in range(3):
    vu = G(uu)
    uu = p(ux - sqrt1(-((vx + vu) ** 2)))
assert vu == G(uu)
delta = p(ux - uu)
# sqrt(Δ²+(vx−vu)²)=Δ+(vx−vu)²/(2Δ)−... thus use the reciprocal of Δ
top = p(delta + B**2 / 24 + (2 - delta) * (vx - vu) ** 2 / 2 - (vx - vu) ** 4 / 8)
right = p(2 * vx)
left = p(2 * (asin(vx + vu) - asin(vx)))
P = p(top * 2 + right + left)

target = (
    2
    + 4 * (k - 1) * e
    + (-4 * k**2 + 20 * k - 4) * e**2
    + (7 * k**3 - 90 * k**2 + 96 * k + 10) * e**3 / 3
    - 2 * (6 * k**4 - 42 * k**3 + 120 * k**2 + 3 * k - 14) * e**4 / 3
)
assert expand(P + 4 * k * (k - 2) ** 2 * e**4 - target) == 0
print("Verified perimeter through degree four.")
print("Upper ordinate right", vx)
print("Upper ordinate left", vu)
print("Corrected profile", expand(target))
