# Independent check of the fast scan on windows of consecutive k:
#   - a_p for every residue class from PARI (ellap), not from the C point counts;
#   - exact conductors from PARI (ellglobalred) for every curve in the window;
#   - float64 numpy accumulation.
# Compares with the C scan output (run with THR = -100 on the same window): the scan value must equal
#   exact bound + (2 log(m / rad m) + 2 log(blockmax/|k|)) / L     (m = prime-to-6 part of |k|)
# up to float32 rounding, and in particular must never be smaller than the exact bound by more than 1e-4.
import sys, math, subprocess, os
import numpy as np
from cypari import pari
sys.path.insert(0, './src')
from crosscheck import arch
BIN = './bin/mordell'
Delta = float(sys.argv[1]); L = 2 * math.pi * Delta; X = math.exp(L)
primes = [int(p) for p in pari.primes([5, int(X)])]
def term(p, ap):
    lp = math.log(p); s0, s1 = 2, ap; m = 1; pm = p; T = 0.0
    while pm <= X:
        T += lp * s1 / pm * (1 - m * lp / L); s0, s1 = s1, ap * s1 - p * s0; m += 1; pm *= p
    return T
tabs = []
for p in primes:
    if p % 3 == 2:
        if p * p > X: continue
        w = np.full(p, -2 / L * term(p, 0)); w[0] = 0.0
    else:
        w = np.zeros(p)
        for r in range(1, p):
            w[r] = -2 / L * term(p, int(pari.ellap(pari.ellinit([0, 0, 0, 0, r]), p)))
    tabs.append((p, w))
print("tables from PARI:", len(tabs), flush=True)
T2good = -2 / L * term(2, 0)
tot = 0; worst_low = 0.0; worst_abs = 0.0
for spec in sys.argv[2:]:
    sign, lo, n = spec.split(':'); sign = int(sign); lo = int(lo); n = int(n); hi = lo + n - 1
    out = './out/win_%d_%d.txt' % (sign, lo)
    subprocess.run([BIN, 'scan', str(sign), str(lo), str(hi), str(Delta), '-100', out], check=True, stdout=subprocess.DEVNULL)
    scan = {}
    for l in open(out):
        a, b = l.split(); scan[int(a)] = float(b)
    kap = np.arange(lo, hi + 1, dtype=np.int64) * sign
    acc = np.zeros(n)
    for p, w in tabs: acc += w[np.mod(kap, p)]
    nchk = 0
    for i in range(n):
        k = int(kap[i])
        if any(k % q ** 6 == 0 for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83)):
            assert k not in scan; continue
        E = pari.ellinit([0, 0, 0, 0, k]); N = int(pari.ellglobalred(E)[0])
        b = math.log(N) / L + arch(L) + acc[i] + (T2good if N % 2 else 0.0)
        m = abs(k)
        while m % 2 == 0: m //= 2
        while m % 3 == 0: m //= 3
        N6 = N
        while N6 % 2 == 0: N6 //= 2
        while N6 % 3 == 0: N6 //= 3
        blockmax = lo + ((abs(k) - lo) // 8192) * 8192 + 8191
        if blockmax > hi: blockmax = hi
        slack = (2 * math.log(m) - math.log(N6) + 2 * math.log(blockmax / abs(k))) / L
        d = scan[k] - b
        worst_low = min(worst_low, d); worst_abs = max(worst_abs, abs(d - slack)); nchk += 1
    tot += nchk
    print("window sign=%d [%d,%d]: %d curves; min(scan - exact) = %.2e; max |scan - exact - slack| = %.2e" % (sign, lo, hi, nchk, worst_low, worst_abs), flush=True)
print("TOTAL curves checked:", tot, " min(scan-exact) = %.3e" % worst_low, " max|scan-exact-slack| = %.3e" % worst_abs)
