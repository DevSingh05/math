"""Exact finite checks for the fixed-field loss. Python 3.10+."""

from fractions import Fraction as Q
from math import gcd, isqrt


def factors(n):
    d = {}
    k = 2
    while k * k <= n:
        while n % k == 0:
            n //= k
            d[k] = d.get(k, 0) + 1
        k += 1
    if n > 1:
        d[n] = 1
    return d


def good(p):
    if p <= 23 or factors(p) != {p: 1}:
        return False
    if any(len(factors(2 * p + s)) == 1 or set(factors(p + s)) == {2} for s in (-1, 1)):
        return False
    for b in range(2, isqrt(2 * p) + 1):
        t = b * b
        while t <= 2 * p:
            if t * b - 1 == p * (b - 1) or t * b + 1 == p * (b + 1):
                return False
            t *= b
    return True


def totientsum(n):
    # Independent pairing of primitive residues, grouping by common gcd.
    return sum(gcd(i, n) == gcd(j, n) for i in range(n) for j in range(n))


def branch(p):
    m = min([8] + [u for u in (3, 4, 5, 7) if (p + 1) % u == 0])
    c = Q(2, p * (p * p - 1))
    h = Q(2, p)
    A = Q(1, p) + Q((p - 1) * (p * p - 1), m * p**3)
    inner = c * c + h * h
    outer = Q(0)
    for n in (p - 1, p + 1):
        inside = totientsum(n // 2)
        inner += Q(totientsum(n // 2) - 1, n * n)
        outer += Q(totientsum(n) - inside, n * n)
    B = (inner + outer) / 2
    I = c * c + h * h + ((1 - c - h) ** 2 + (p * c) ** 2) / 2
    assert inner < B and I < Q(1, 2)
    assert A != B
    return ("A" if A > B else "B", m, A, B)


def maximal_cost(p):
    # Giudici, Theorem 3.5. All proper odd indices are multiples of these.
    out = [x for x in (p * (p - 1) // 2, p * (p + 1) // 2) if x % 2]
    if p % 8 in (3, 5):
        out.append(p * (p * p - 1) // 24)
    assert all(x % 2 and x % p == 0 for x in out)
    return out


def loss(d, trace=False):
    S = (2,) if trace else (2, 3, 5, 7)
    Omega = sum(v for q, v in factors(d).items() if q in S)
    for q in S:
        while d % q == 0:
            d //= q
    pool = []
    for p in factors(d):
        if not good(p):
            continue
        options = maximal_cost(p) if trace or branch(p)[0] == "B" else [p * p]
        pool.append([r for r in options if d % r == 0])

    def compute(i, n):
        if i == len(pool):
            return 0
        return max(
            [compute(i + 1, n)]
            + [1 + compute(i + 1, n // r) for r in pool[i] if n % r == 0]
        )

    return Omega + compute(0, d)


if __name__ == "__main__":
    assert gcd(5 * 2161, 11 * 4753) == 1
    for p in [47, 67]:
        assert good(p)
        print(p, branch(p), maximal_cost(p))
    for d, p, t in [
        (1, 0, 0),
        (47, 0, 0),
        (47**2, 1, 0),
        (12529, 1, 1),
        (47**2 * 12529, 2, 1),
        (2**4 * 3 * 5 * 7 * 47**2 * 12529, 9, 5),
        (3 * 5 * 7, 3, 0),
    ]:
        print(d, loss(d), loss(d, True))
        assert loss(d) == p and loss(d, True) == t
