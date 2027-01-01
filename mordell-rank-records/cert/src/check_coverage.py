#!/usr/bin/env python3
# Coverage check for the scan logs (standard library only).
# For every log it recomputes the exact number of sixth-power-free integers in the scanned interval,
#   Q6(b) - Q6(a-1),  Q6(x) = sum_d mu(d) floor(x / d^6),
# and compares it with the number of curves the scan reports having processed; it also checks that the
# intervals of each sign are contiguous and start at 1.
import re, sys, glob
def mu_list(n):
    mu = [1] * (n + 1); isp = [True] * (n + 1)
    for p in range(2, n + 1):
        if isp[p]:
            for m in range(p, n + 1, p):
                mu[m] = -mu[m]
                if m > p: isp[m] = False
            for m in range(p * p, n + 1, p * p): mu[m] = 0
    return mu
MU = mu_list(300)
def Q6(x): return sum(MU[d] * (x // d ** 6) for d in range(1, 300) if d ** 6 <= x)
recs = {}
for f in sys.argv[1:]:
    t = open(f).read()
    m = re.search(r'scan sign=(-?\d+) k in \[(\d+),(\d+)\] Delta=([\d.]+) X=[\d.]+ tables=\d+ thr=([\d.]+)', t)
    c = re.search(r'sixth-power-free curves=(\d+) skipped\(not sixth-power-free\)=(\d+) survivors=(\d+)', t)
    assert m and c, f
    s, a, b = int(m.group(1)), int(m.group(2)), int(m.group(3))
    n, sk, sv = map(int, c.groups())
    assert n == Q6(b) - Q6(a - 1), (f, n, Q6(b) - Q6(a - 1))
    assert n + sk == b - a + 1, f
    recs.setdefault((s, m.group(4), m.group(5)), []).append((a, b, n, sv))
for (s, D, thr), L in sorted(recs.items()):
    L.sort(); assert L[0][0] == 1
    for (a1, b1, _, _), (a2, b2, _, _) in zip(L, L[1:]): assert a2 == b1 + 1
    print("sign %+d  Delta %s  threshold %s : %d interval(s) covering k = 1 .. %d without gaps; curves %d = exact count of sixth-power-free k; survivors %d"
          % (s, D, thr, len(L), L[-1][1], sum(x[2] for x in L), sum(x[3] for x in L)))
