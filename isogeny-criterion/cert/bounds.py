#!/usr/bin/env python3
"""
Pair-specific certified bound from the master inequality (Theorem 5.3 of main.tex).

  usage:  python bounds.py N N'
prints, for two non-isogenous elliptic curves over Q of conductors N, N':
  D = (N N')^3 / gcd(N,N')^2,  the uniform bound (log D)^2 of Theorem 1.4 (when D <= 10^48),
  and the least x = e^{2 lam} on the grid lam in {1.000, 1.001, ...} for which Arb certifies
      2(sinh lam - lam) + kappa - E(lam)  >  log D + sum_{p | N N'} tau_p(lam),
  so that some prime p < x, p not dividing N N', has a_p(E) != a_p(E').
"""
import sys, math
from flint import arb, ctx
from certify import KAPPA, G, Efun, gminus
ctx.prec = 128

def factor(n):
    f = {}; d = 2
    while d*d <= n:
        while n % d == 0: f[d] = f.get(d, 0)+1; n //= d
        d += 1
    if n > 1: f[n] = f.get(n, 0)+1
    return f

def tau(p, lam):
    L = 2*lam; lp = arb(p).log(); s = arb(0); j = 1
    while True:
        u = j*lp
        if u > L: break
        q = (-u/2).exp()
        s += (1 + (2+q)**2)*q*gminus(u, L)
        j += 1
    return lp*s/(2*G(lam))

def pair_bound(N1, N2):
    g = math.gcd(N1, N2)
    Z = 3*(arb(N1).log() + arb(N2).log()) - 2*arb(g).log()
    bad = sorted(set(factor(N1)) | set(factor(N2)))
    k = 1000
    while True:
        lam = arb(k)/1000
        lhs = 2*G(lam) + KAPPA - Efun(lam)
        rhs = Z + sum((tau(p, lam) for p in bad), arb(0))
        if lhs > rhs: break
        k += 1
    return float(Z.mid()), k/1000.0, math.exp(2*k/1000.0)

if __name__ == "__main__":
    N1, N2 = int(sys.argv[1]), int(sys.argv[2])
    Z, lam, x = pair_bound(N1, N2)
    print("log D = %.4f   Theorem 1.4 bound (log D)^2 = %.1f%s" % (Z, Z*Z, "" if Z <= 48*math.log(10) else "  (D > 10^48: use Theorem 1.5)"))
    print("pair-specific certified bound: lam = %.3f, x = %.1f" % (lam, x))
