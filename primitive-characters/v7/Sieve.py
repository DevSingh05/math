"""Exact rational checks for sifting two classes from the primes.

The bracket 4.25 < beta < 4.27 is input from Booker and Browning.
This checks numerical bounds, independent of the analytic sieve.
"""

from fractions import Fraction as Q
from itertools import product
from math import gcd, lcm, prod


def log_lower(x):
    """Integrate the first eight terms of the atanh derivative."""
    assert x > 1
    z = (x - 1) / (x + 1)
    return sum(2 * z**j / j for j in range(1, 16, 2))


b, end = Q(".109"), Q(".118")
pmin, pmax = Q(".032"), Q(".040")
rmin, rmax = Q(".071"), Q(".074")
delta = Q(".0002")
level, enlarged = Q(".50"), Q(".5001")
lo, hi = Q("4.25"), Q("4.27")
gain = Q("1e-10")
assert b < level / hi < level / lo + gain < end
assert b > 0 and end < 1
s0 = level / b
assert s0 > hi
assert 2 < level / end - 1 <= s0 - 1 < min(lo, 4)

# Exponents have strict slack for dyadic cutoffs and fixed moduli.
assert 0 < delta < Q(".001")
assert 40 * delta < pmin < pmax < Q(".05") - 7 * delta
assert pmax < rmin < rmax < b
assert pmin + rmin > Q(".1") + 12 * delta
assert Q(3, 5) * pmax + rmax < Q(".1") - 4 * delta
assert enlarged < level + delta
print(
    "Strict dyadic margins",
    pmin - 40 * delta,
    Q(".05") - 7 * delta - pmax,
    pmin + rmin - Q(".1") - 12 * delta,
    Q(".1") - 4 * delta - Q(3, 5) * pmax - rmax,
    level + delta - enlarged,
)

# R=X^rho / log^(B/2), R'=X^rp, q=X^t.
width = (enlarged - level) / 2
assert width == Q(".00005") < pmin
bound = Q(".196")
for t, p, r in product((b, end), (pmin, pmax), (rmin, rmax)):
    rho, rp = (level - t) / 2, (enlarged - t) / 2
    assert t < rho < rp < 2 * t
    assert rp <= Q(".19555") < bound
    assert rp - min(p, r) < rho
    assert Q(".076") < rho - p - r < rp - p - r < Q(".093") < t
    assert (rp - p - r) ** 2 / 2 - (rho - p - r) ** 2 / 2 > Q("3.7e-6")

jmax, kmax = bound // pmin, bound // rmin
pairs = [
    (j, k)
    for j in range(1, jmax + 1)
    for k in range(1, kmax + 1)
    if pmin * j + rmin * k < bound
]
assert max(j * k for j, k in pairs) == 3
print("Possible witness factor counts", pairs)
assert 2 * log_lower(pmax / pmin) > Q(".44")
assert 2 * log_lower(rmax / rmin) > Q(".08")

# gamma <= H_32 - log(32), log(10/3)>6/5 imply exp(-2 gamma)>3/10.
assert sum(Q(1, j) for j in range(1, 33)) - 5 * log_lower(Q(2)) < Q(".6")
assert log_lower(Q(10, 3)) > Q("1.2")
assert Q(".3") / end**2 > 17
assert 2 / Q(".3") < 7

# The Selberg improvement beats the Buchstab loss uniformly over beta.
h_added = 17 * Q("3.7e-6") * Q(".44") * Q(".08") / 3
c, eta = Q("6e-7"), Q("5e-7")
assert h_added > Q("7e-7") > c
assert c / (1 + c) > eta
numerator = eta * (s0**2 - hi**2)
assert numerator > Q("1e-6")
assert lo - 1 > 2
assert 2 * hi < 9
assert 2 * hi**2 * gain < Q("4e-9")
assert 9 * 7 * Q("4e-9") < Q("1e-6")
print("Added normalized denominator at least", h_added)
print("Numerator at the old endpoint above", numerator)
print("Stated conservative numerator margin", Q("1e-6") - 9 * 7 * Q("4e-9"))

# Check inversion and diagonalization on a divisor-closed set.
# Start with a threshold at 100 and adjoin divisors of two larger elements.
primes = (5, 7, 11, 13, 17)
factors = {
    prod(p for p, use in zip(primes, mask) if use): tuple(
        p for p, use in zip(primes, mask) if use
    )
    for mask in product((False, True), repeat=len(primes))
}
mu = {k: (-1) ** len(v) for k, v in factors.items()}
g = {k: prod((Q(2, p - 1) for p in v), start=Q(1)) for k, v in factors.items()}
h = {k: prod((Q(2, p - 3) for p in v), start=Q(1)) for k, v in factors.items()}
D = [d for d in factors if d <= 100 or (5 * 11 * 13) % d == 0 or (7 * 11 * 17) % d == 0]
G = sum(h[d] for d in D)
weights = {
    d: sum(mu[k // d] * mu[k] * h[k] for k in D if k % d == 0) / (g[d] * G) for d in D
}
assert weights[1] == 1
for k in D:
    assert sum(g[d] * weights[d] for d in D if d % k == 0) == mu[k] * h[k] / G
    assert abs(weights[k]) <= h[k] / g[k] <= 2 ** len(factors[k])
for d, e in product(D, repeat=2):
    assert sum(1 / h[k] for k in D if gcd(d, e) % k == 0) == 1 / g[gcd(d, e)]
assert (
    sum(weights[d] * weights[e] * g[lcm(d, e)] for d, e in product(D, repeat=2))
    == 1 / G
)
print("Exact Selberg identity on", len(D), "divisors, main factor", 1 / G)
