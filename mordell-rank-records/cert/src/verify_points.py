#!/usr/bin/env python3
# Standard-library-only verifier for the rank lower bounds.
# Input: JSON  { "k": {"points": [[x,y],...], "cert": [[p, e, [bits...]], ...]}, ... }  (x, y rationals as strings)
# For each k it checks, in exact arithmetic:
#   1. k is not a perfect cube (so E_k(Q) has no point of order 2, and E(Q)/2E(Q) has F_2-dimension rank E(Q));
#   2. every listed point lies on y^2 = x^3 + k;
#   3. each certificate row (p, e, bits): p is a prime not dividing 6k nor any denominator, e^3 + k = 0 mod p,
#      and bits[i] = [ (x(P_i) - e) is a non-residue mod p ]  (never zero);
#      P -> Legendre((x(P) - e)/p) is a homomorphism E(Q) -> {+-1} that is trivial on 2E(Q);
#   4. the rows form an F_2 matrix of rank = number of points.
# Then the points are independent in E(Q)/2E(Q), hence rank E_k(Q) >= number of points.
import json, sys
from fractions import Fraction
def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0: return False
        i += 2
    return True
def icbrt(n):
    lo, hi = 0, 1 << 22
    while lo < hi:
        mid = (lo + hi) // 2
        if mid ** 3 < n: lo = mid + 1
        else: hi = mid
    return lo
def rank_f2(rows):
    rows = [sum(b << j for j, b in enumerate(r)) for r in rows]; rk = 0
    basis = []
    for v in rows:
        for b in basis: v = min(v, v ^ b)
        if v: basis.append(v); basis.sort(reverse=True); rk += 1
    return rk
def check(k, rec):
    assert icbrt(abs(k)) ** 3 != abs(k), "cube"
    pts = [(Fraction(x), Fraction(y)) for x, y in rec["points"]]
    for x, y in pts: assert y * y == x ** 3 + k, "not on curve"
    rows = []
    for p, e, bits in rec["cert"]:
        assert is_prime(p) and p > 3 and k % p != 0 and (e ** 3 + k) % p == 0
        assert len(bits) == len(pts)
        for (x, y), b in zip(pts, bits):
            assert x.denominator % p != 0
            t = (x.numerator * pow(x.denominator, p - 2, p) - e) % p
            assert t != 0
            ls = pow(t, (p - 1) // 2, p)
            assert (ls == 1 and b == 0) or (ls == p - 1 and b == 1)
        rows.append(bits)
    assert rank_f2(rows) == len(pts), "rank deficient"
    return len(pts)
if __name__ == "__main__":
    d = json.load(open(sys.argv[1])); need = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    hist = {}
    for ks, rec in d.items():
        r = check(int(ks), rec); hist[r] = hist.get(r, 0) + 1
        assert r >= need
    print("verified", len(d), "curves; number of curves by certified lower bound for the rank:", dict(sorted(hist.items())))
