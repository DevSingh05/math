# Independent recomputation of the explicit-formula bound with a_p and conductors from PARI (ellap, ellglobalred),
# exactly rounded summation (math.fsum).  Shares no code with mordell.c.
import sys, math
from cypari import pari
import numpy as np
pari.allocatemem(10**9)
EUL = 0.57721566490153286060651209008240243
def arch(L):
    li2 = sum(math.exp(-n * L) / n ** 2 for n in range(1, 60))
    return (-2 * math.log(2 * math.pi) - 2 * EUL) / L + 2 / L ** 2 * (math.pi ** 2 / 6 - li2)
_pr = {}
def primes_upto(X):
    X = int(X)
    if X not in _pr: _pr[X] = [int(p) for p in pari.primes([2, X])]
    return _pr[X]
def bound(k, Delta):
    E = pari.ellinit([0, 0, 0, 0, k]); N = int(pari.ellglobalred(E)[0])
    L = 2 * math.pi * Delta; X = math.exp(L)
    terms = []
    for p in primes_upto(X):
        ap = int(pari.ellap(E, p)); lp = math.log(p)
        if N % p == 0:
            m = 1; pm = p
            while pm <= X:
                terms.append(lp * ap ** m / pm * (1 - m * lp / L)); m += 1; pm *= p
            continue
        if ap == 0 and p * p > X: continue
        s0, s1 = 2, ap; m = 1; pm = p
        while pm <= X:
            terms.append(lp * s1 / pm * (1 - m * lp / L))
            s0, s1 = s1, ap * s1 - p * s0; m += 1; pm *= p
    return math.log(N) / L + arch(L) - 2 / L * math.fsum(terms), N
if __name__ == "__main__":
    Delta = float(sys.argv[1]); f = sys.argv[2]; col = int(sys.argv[3]); out = open(sys.argv[4], 'w')
    mx = 0.0; n = 0
    for line in open(f):
        w = line.split(); k = int(w[0]); c = float(w[col])
        b, N = bound(k, Delta)
        d = abs(b - c); mx = max(mx, d); n += 1
        out.write("%d %d %.12f %.9f %.3e\n" % (k, N, b, c, d))
        if n % 500 == 0: print(n, "max |python - C| so far %.3e" % mx, flush=True)
    print("curves %d  Delta %.3f  max |python - C| = %.3e" % (n, Delta, mx))
