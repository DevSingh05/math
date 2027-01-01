# Lower bounds for the rank: points from PARI's 2-descent (ellrank), then an exact, PARI-free independence certificate.
# The PARI upper bound (which assumes GRH for a cubic field) is only logged, as a cross-check; it is not used in any proof.
import sys, json, time
from fractions import Fraction
from cypari import pari
sys.path.insert(0, './src')
import points as P
pari.allocatemem(2*10**9)
inp, outp = sys.argv[1], sys.argv[2]
P_f2 = P.f2_rows
P.f2_rows = lambda k, pts: P_f2(k, pts, nprimes=80)
def tofrac(g):
    s = str(g)
    return Fraction(s)
res = {}
ks = [int(l.split()[0]) for l in open(inp) if l.strip()]
for n, k in enumerate(ks):
    t = time.time()
    E = pari.ellinit([0, 0, 0, 0, k])
    r = pari.ellrank(E)
    lo, hi = int(r[0]), int(r[1])
    pts = [(tofrac(pt[0]), tofrac(pt[1])) for pt in r[3]]
    if pts: sel, cert = P.independent_points(k, pts)
    else: sel, cert = [], []
    res[str(k)] = {"pari_lower": lo, "pari_upper": hi, "pari_sha2": int(r[2]),
                   "points": [[str(a), str(b)] for a, b in sel], "cert": [[p, e, row] for (p, e), row in cert]}
    print(k, lo, hi, int(r[2]), len(sel), "%.1fs" % (time.time() - t), flush=True)
json.dump(res, open(outp, 'w'))
