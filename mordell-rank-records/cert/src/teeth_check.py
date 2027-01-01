# Independent discovery route (integral-point sieve, as in Womack's search): find k with many small integral points,
# compute their ranks by PARI's descent, and check that every k of rank >= 7 found this way is in the census.
import sys, json, numpy as np
from cypari import pari
pari.allocatemem(2*10**9)
KMAX = 2520963512
thr = int(sys.argv[1])
ys = np.arange(1, 50210, dtype=np.int64); y2 = ys * ys
chunks = []
for x in range(-1361, 1362):
    k = y2 - x ** 3
    k = k[(np.abs(k) <= KMAX) & (k != 0)]
    chunks.append(k)
allk = np.concatenate(chunks); del chunks
u, c = np.unique(allk, return_counts=True); del allk
cand = u[c >= thr]
print("pairs give", len(u), "distinct k; with >=", thr, "small integral points:", len(cand), flush=True)
census = {int(l.split()[0]): int(l.split()[1]) for l in open('r8/census_rank_ge7.txt') if not l.startswith('#')}
def sixfree(k):
    k = abs(k)
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        if k % q ** 6 == 0: return False
    return True
found = {}; bad = []
for k in map(int, cand):
    if not sixfree(k): continue
    r = pari.ellrank(pari.ellinit([0, 0, 0, 0, k])); lo = int(r[0])
    found[lo] = found.get(lo, 0) + 1
    if lo >= 7 and census.get(k) != lo: bad.append((k, lo, census.get(k)))
    if lo < 7 and k in census: bad.append((k, lo, census.get(k)))
print("rank histogram (PARI lower bounds) of the candidates:", dict(sorted(found.items())))
print("candidates of rank >= 7 found by this route:", sum(v for r, v in found.items() if r >= 7), " inconsistencies with the census:", bad)
