"""Semiprime inputs P = u*v (u prime, v a fixed small prime >= 5), P <= X.
Counts, per column a=0,1,2 and carry K, how often the digit d_a(P) = P mod (n+3m+a) is prime,
n = isqrt(P), m = floor(P^(1/4)/3 + 1/2).  Compares with the local-factor prediction
  pred(v,a,K) = B_{aK} * (v-1)^2/(v (v^2-v+1)) * sum_{n<=sqrt(X)} pi(n)/log(n^2/v),
B_{aK} = C/4 * [[10,10,8],[5,4,5]].  (For v -> infinity the v-factor is ~1/v, as in eq. (model).)
Usage: python count_semiprimes.py 1e11
"""
import sys, math, time
import numpy as np

X = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10**9
VS = [5, 7, 11, 13, 17, 19, 23, 29, 31]
CUTS = [X // 100, X // 10, X]
t0 = time.time()

U = X // min(VS)
root = int(math.isqrt(U)) + 1
small = np.ones(root + 1, dtype=bool); small[:2] = False
for i in range(2, int(root**0.5) + 1):
    if small[i]: small[i*i::i] = False
base = np.nonzero(small)[0][1:]          # odd base primes

nmax = int(math.isqrt(X)) + 2
DMAX = nmax + 3 * (int(X**0.25 / 3) + 3) + 5
isp = np.ones(DMAX + 1, dtype=bool); isp[:2] = False
for i in range(2, int(DMAX**0.5) + 1):
    if isp[i]: isp[i*i::i] = False

# counts[cut, v, a, Kbin]; Kbin 0: K=1, 1: K=2, 2: other
cnt = np.zeros((len(CUTS), len(VS), 3, 3), dtype=np.int64)
tot = np.zeros((len(CUTS), len(VS)), dtype=np.int64)

def process(u):
    for vi, v in enumerate(VS):
        uu = u[u <= X // v]
        if uu.size == 0: continue
        uu = uu[uu != v]
        P = uu * v
        n = np.floor(np.sqrt(P.astype(np.float64))).astype(np.int64)
        n[n * n > P] -= 1; n[(n + 1) * (n + 1) <= P] += 1
        m = np.floor(P.astype(np.float64) ** 0.25 / 3 + 0.5).astype(np.int64)
        for _ in range(2):
            bad = (6 * m - 3) ** 4 > 16 * P; m[bad] -= 1
            bad = (6 * (m + 1) - 3) ** 4 <= 16 * P; m[bad] += 1
        cutidx = [P <= c for c in CUTS[:-1]]
        for ci, msk in enumerate(cutidx): tot[ci, vi] += int(msk.sum())
        tot[-1, vi] += P.size
        for a in range(3):
            t = 3 * m + a
            b = n + t
            q = P // b
            d = P - q * b
            K = q - (n - t)
            hit = isp[d] & (b >= 2)
            kb = np.where(K == 1, 0, np.where(K == 2, 1, 2))
            key = kb[hit]
            cnt[-1, vi, a] += np.bincount(key, minlength=3)
            for ci, msk in enumerate(cutidx):
                cnt[ci, vi, a] += np.bincount(kb[hit & msk], minlength=3)

SEG = 1 << 24                      # odd numbers per segment
lo = 3
process(np.array([2, 3], dtype=np.int64)[:1])   # u = 2
while lo <= U:
    hi = min(lo + 2 * SEG, U + 1 + ((U + 1 - lo) % 2))
    size = (hi - lo + 1) // 2      # odds lo, lo+2, ...
    sv = np.ones(size, dtype=bool)
    for p in base:
        if p * p >= hi: break
        st = max(p * p, ((lo + p - 1) // p) * p)
        if st % 2 == 0: st += p
        sv[(st - lo) // 2::p] = False
    u = (np.nonzero(sv)[0].astype(np.int64) * 2 + lo)
    u = u[u <= U]
    process(u)
    lo += 2 * size

C = 1.0
for l in np.nonzero(isp)[0]:
    if l >= 5: C *= 1 + 1 / (l * (l - 1))
C *= math.exp(1.0 / DMAX)  # tail of product, negligible
Bw = np.array([[10, 10, 8], [5, 4, 5]], dtype=float) * C / 4   # [K-1][a]
pi = np.cumsum(isp).astype(np.float64)

print(f"X={X:.3e}  C={C:.6f}  elapsed={time.time()-t0:.1f}s")
for ci, cut in enumerate(CUTS):
    nm = int(math.isqrt(cut))
    print(f"\n=== P <= {cut:.3e} ===")
    agg = np.zeros((3, 3)); aggp = np.zeros((2, 3)); aggp2 = np.zeros((2, 3))
    for vi, v in enumerate(VS):
        ns = np.arange(max(8, int(math.isqrt(4 * v)) + 2), nm + 1)
        lg = np.log(ns.astype(float) ** 2 / v)
        S = float((pi[ns] / lg).sum())
        fac = (v - 1) ** 2 / (v * (v * v - v + 1))
        pred = Bw * fac * S
        # refined: exact digit windows of the two carries in each row (finite-size boundary effect removed)
        pred2 = np.zeros((2, 3))
        mm = np.floor(np.sqrt(ns.astype(float)) / 3 + 0.5).astype(np.int64)
        for a in range(3):
            t = 3 * mm + a; b = ns + t; z1 = b - t * t
            lo1 = np.maximum(0, -z1); hi1 = np.minimum(2 * ns - z1, b - 1)
            hi2 = np.minimum(2 * ns - z1 - b, b - 1)
            c1 = np.where(hi1 >= lo1, pi[np.clip(hi1, 0, DMAX)] - pi[np.clip(lo1 - 1, 0, DMAX)], 0.0)
            c2 = np.where(hi2 >= 0, pi[np.clip(hi2, 0, DMAX)], 0.0)
            pred2[0, a] = Bw[0, a] * fac * float((c1 / lg).sum())
            pred2[1, a] = Bw[1, a] * fac * float((c2 / lg).sum())
        aggp2 += pred2
        c = cnt[ci, vi].T.astype(float)      # [Kbin][a]
        agg += c; aggp += pred
        col = c[:2].sum(0); allc = col.sum()
        print(f"v={v:2d} semiprimes={tot[ci,vi]:>10d} hits K=1 {c[0].astype(int).tolist()} K=2 {c[1].astype(int).tolist()} other-K {c[2].astype(int).tolist()}")
        print(f"      column shares x42: {np.round(42*col/allc,3).tolist()} (target 15,14,13; 1-sigma ~ {42*math.sqrt(0.33*0.67/allc):.3f})")
        print(f"      K=1 x28/rowsum: {np.round(28*c[0]/c[0].sum(),3).tolist()} (target 10,10,8)   K=2 x14/rowsum: {np.round(14*c[1]/c[1].sum(),3).tolist()} (target 5,4,5)   K1/K2 total: {c[0].sum()/c[1].sum():.4f} (target 2)")
        print(f"      observed/predicted absolute: K=1 {np.round(c[0]/pred[0],4).tolist()} K=2 {np.round(c[1]/pred[1],4).tolist()}")
        print(f"      observed/refined-predicted:  K=1 {np.round(c[0]/pred2[0],4).tolist()} K=2 {np.round(c[1]/pred2[1],4).tolist()}")
    col = agg[:2].sum(0); allc = col.sum()
    print(f"ALL v: column shares x42: {np.round(42*col/allc,4).tolist()} (1-sigma ~ {42*math.sqrt(0.33*0.67/allc):.4f});  K=1 x28: {np.round(28*agg[0]/agg[0].sum(),4).tolist()}  K=2 x14: {np.round(14*agg[1]/agg[1].sum(),4).tolist()}  K1/K2: {agg[0].sum()/agg[1].sum():.4f}")
    print(f"ALL v: observed/predicted: K=1 {np.round(agg[0]/aggp[0],4).tolist()} K=2 {np.round(agg[1]/aggp[1],4).tolist()}")
    print(f"ALL v: observed/refined-predicted: K=1 {np.round(agg[0]/aggp2[0],4).tolist()} K=2 {np.round(agg[1]/aggp2[1],4).tolist()}   (1-sigma per cell ~ {1/math.sqrt(agg[:2].min()):.4f})")
print(f"total elapsed {time.time()-t0:.1f}s")
