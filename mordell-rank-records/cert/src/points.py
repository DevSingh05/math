# Point search and exact independence certificates on E_k : y^2 = x^3 + k.
import math, sys, json
from fractions import Fraction
import numpy as np

def integer_points(k, xmax=2000000):
    """all integer points with y > 0 and x <= xmax (exact check in Python integers)"""
    xmin = -int(round(abs(k) ** (1/3))) - 2 if k > 0 else int(round(abs(k) ** (1/3))) - 2
    pts = []
    step = 1 << 20
    for a in range(xmin, xmax + 1, step):
        x = np.arange(a, min(a + step, xmax + 1), dtype=np.int64)
        v = x * x * x + k                       # |x| <= 2e6, |k| < 1e12 : no int64 overflow
        m = v > 0
        x = x[m]; v = v[m]
        s = np.floor(np.sqrt(v.astype(np.float64))).astype(np.int64)
        for d in (-1, 0, 1):
            t = s + d
            hit = (t * t == v) & (t > 0)
            for xi in x[hit]:
                xi = int(xi); y = math.isqrt(xi ** 3 + k)
                assert y * y == xi ** 3 + k
                pts.append((xi, y))
    return sorted(set(pts))

def rational_points(k, dmax=40, amax=400000):
    """points x = a/d^2, y = b/d^3 with 2 <= d <= dmax, gcd(a,d)=1, |a| <= amax"""
    pts = []
    for d in range(2, dmax + 1):
        d6 = d ** 6
        lo = -int((abs(k) * d6) ** (1/3)) - 2 if k > 0 else int((abs(k) * d6) ** (1/3)) - 2
        a = np.arange(lo, amax + 1, dtype=np.int64)
        a = a[np.gcd(a, d) == 1]
        # exact arithmetic in Python ints via object arrays would be slow; filter with modular tests first
        ok = np.ones(len(a), dtype=bool)
        for q in (64, 63, 65, 11, 13, 17, 19, 23, 29, 31, 37, 41):
            sq = np.zeros(q, dtype=bool); sq[(np.arange(q) ** 2) % q] = True
            r = (a % q); val = (r * r % q * r + (k * d6) % q) % q
            ok &= sq[val]
        for ai in a[ok]:
            ai = int(ai); v = ai ** 3 + k * d6
            if v > 0:
                b = math.isqrt(v)
                if b * b == v: pts.append((Fraction(ai, d * d), Fraction(b, d ** 3)))
    return pts

def on_curve(k, P):
    x, y = Fraction(P[0]), Fraction(P[1])
    return y * y == x ** 3 + k

def legendre(a, p):
    a %= p
    if a == 0: return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1

def primes_from(n):
    def isp(m):
        if m < 2: return False
        i = 2
        while i * i <= m:
            if m % i == 0: return False
            i += 1
        return True
    while True:
        n += 1
        if isp(n): yield n

def f2_rows(k, pts, nprimes=400):
    """rows over F_2: for good primes p and roots e of x^3 + k mod p, the vector of Legendre symbols ((x(P_i) - e)/p).
    Each row is a homomorphism E(Q) -> {+-1} vanishing on 2E(Q) (valid when no P_i reduces to infinity or to (e,0))."""
    rows = []; info = []
    cnt = 0
    for p in primes_from(5):
        if cnt >= nprimes: break
        if (6 * k) % p == 0: continue
        if any(Fraction(P[0]).denominator % p == 0 for P in pts): continue
        roots = [e for e in range(p) if (e ** 3 + k) % p == 0] if p < 20000 else []
        if not roots: continue
        cnt += 1
        for e in roots:
            row = []; okrow = True
            for P in pts:
                x = Fraction(P[0]); xm = x.numerator * pow(x.denominator, -1, p) % p
                l = legendre(xm - e, p)
                if l == 0: okrow = False; break
                row.append(0 if l == 1 else 1)
            if okrow: rows.append(row); info.append((p, e))
    return rows, info

def f2_rank(rows, n):
    """rank over F_2 and indices of a maximal independent subset of columns (points)"""
    M = [sum(b << j for j, b in enumerate(r)) for r in rows]
    piv_cols = []; rank = 0
    M = M[:]
    for col in range(n):
        piv = None
        for i in range(rank, len(M)):
            if (M[i] >> col) & 1: piv = i; break
        if piv is None: continue
        M[rank], M[piv] = M[piv], M[rank]
        for i in range(len(M)):
            if i != rank and (M[i] >> col) & 1: M[i] ^= M[rank]
        piv_cols.append(col); rank += 1
    return rank, piv_cols

def certificate_rows(k, pts, rows, info):
    """choose len(pts) rows forming an invertible F_2 matrix (a compact, checkable certificate)"""
    n = len(pts); chosen = []; basis = []
    for r, inf in zip(rows, info):
        v = sum(b << j for j, b in enumerate(r))
        w = v
        for b in basis: w = min(w, w ^ b)
        if w:
            basis.append(w); basis.sort(reverse=True); chosen.append((inf, r))
            if len(chosen) == n: break
    return chosen

def independent_points(k, pts):
    assert all(on_curve(k, P) for P in pts)
    c = round(abs(k) ** (1/3)); assert all((c + d) ** 3 != abs(k) for d in (-1, 0, 1)), "k is a cube: 2-torsion present"
    rows, info = f2_rows(k, pts)
    r, cols = f2_rank(rows, len(pts))
    sel = [pts[j] for j in cols]
    rows2, info2 = f2_rows(k, sel)
    cert = certificate_rows(k, sel, rows2, info2)
    assert len(cert) == len(sel)
    return sel, cert

if __name__ == "__main__":
    k = int(sys.argv[1])
    ip = integer_points(k)
    print("k =", k, " integer points with y>0, x <= 2e6:", len(ip))
    sel, cert = independent_points(k, [(Fraction(x), Fraction(y)) for x, y in ip])
    print(" independent mod 2E(Q):", len(sel))
    print(" points:", [(int(P[0]), int(P[1])) for P in sel])
