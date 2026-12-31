#!/usr/bin/env python3
# Referee: check of the reduction "m >= 3 -> m = 2" of Proposition 2.2 exactly as the paper states it.
# Type = (condition [with step direction for C1], rectangle, offsets (o,o'), [d_x==1], [d_y==1]).
# Claims tested for m = 3..MMAX:
#  (i)  every instance at m has the type of an instance at m = 2 (specifically the one with distances d_x*, d_y*);
#  (ii) for instances of kind (a) (unit/diagonal steps) the slack equals that of the m=2 instance;
#  (iii) for kinds (b), (c) the slack is >= the slack of the m=2 instance with distances (d_x*, d_y*).
import sys, importlib.util
sys.argv_backup = sys.argv[:]
TEX = sys.argv[1]; MMAX = int(sys.argv[2])
import re
from fractions import Fraction as Fr
src = open(__file__.replace('domin_check.py','cert_check.py')).read().split("CERT = parse(TEX)")[0]
src = src.replace("MMAX = int(sys.argv[2]); BRUTE = int(sys.argv[3]) if len(sys.argv) > 3 else 2", "")
exec(src)                      # reuse only the TeX parser (tex2fr, parse)
CERT = parse(TEX)
ZI = {'A': 0, 'M': 1, 'B': 2}; per = [3, 6, 3]

def instances(sid, m):
    lam, mu, p00, tabs = CERT[sid]
    x = [int(c) for c in '110'*(4*m+1) + '100110'*m + '100'*(4*m+1)]; n = len(x); y = x[::-1]
    zs = [0, 12*m+3, 18*m+3, n]; zone = [0]*(12*m+3) + [1]*(6*m) + [2]*(12*m+3)
    off = [(k - zs[zone[k]]) % per[zone[k]] for k in range(n)]
    L6 = [int(v*6) for v in lam]; M6 = [int(v*6) for v in mu]
    F = [0]*(n+1); G = [0]*(n+1)
    for k in range(n-1, -1, -1): F[k] = F[k+1] + L6[zone[k]]; G[k] = G[k+1] + M6[zone[k]]
    tab = {(ZI[zx], ZI[zy]): [[int(v*6) for v in r] for r in rows] for zx, zy, rows in tabs}
    rects = list(tab)
    def isp(i, j): return i < n and j < n and (zone[i], zone[j]) in tab
    def P(i, j): return F[i] + G[j] + tab[(zone[i], zone[j])][off[i]][off[j]]
    res = {}       # (type, dx, dy) -> slack
    for i in range(n):
        for j in range(n):
            if not isp(i, j): continue
            dx = zs[zone[i]+1] - i; dy = zs[zone[j]+1] - j
            base = ((zone[i], zone[j]), off[i], off[j], dx == 1, dy == 1); p = P(i, j)
            res[(('C3 P>=0',) + base, 'c', dx, dy)] = p
            if isp(i+1, j): res[(('C1 x-step',) + base, 'a', dx, dy)] = p - P(i+1, j)
            if isp(i, j+1): res[(('C1 y-step',) + base, 'a', dx, dy)] = p - P(i, j+1)
            if x[i] == y[j]:
                if isp(i+1, j+1): res[(('C2 diagonal',) + base, 'a', dx, dy)] = p - 6 - P(i+1, j+1)
                elif i+1 < n and j+1 < n:
                    cand = [(max(i+1, zs[a]), max(j+1, zs[b])) for (a, b) in rects if max(i+1, zs[a]) < zs[a+1] and max(j+1, zs[b]) < zs[b+1]]
                    mins = [q for q in cand if not any(r != q and r[0] <= q[0] and r[1] <= q[1] for r in cand)]
                    assert len(mins) == 1, "minimal element not unique"      # claim in step (b)
                    q = mins[0]; assert off[q[0]] == 0 and off[q[1]] == 0 and q[0] == zs[zone[q[0]]] and q[1] == zs[zone[q[1]]]
                    assert zone[q[0]] > zone[i] and zone[q[1]] > zone[j]     # claim in step (b)
                    res[(('C2 jump',) + base, 'b', dx, dy)] = p - 6 - P(*q)
                else: res[(('C3 P>=1',) + base, 'c', dx, dy)] = p - 6
    return res

def star(d, p): return d if d <= 2*p else p + 1 + (d - p - 1) % p    # element of (p,2p] congruent to d mod p
for sid in (4, 5, 6):
    base = instances(sid, 2); types2 = {k[0] for k in base}
    types1 = {k[0] for k in instances(sid, 1)}
    assert all(v >= 0 for v in base.values()) and all(v >= 0 for v in instances(sid, 1).values())
    print(f"sigma_{sid}: {len(types2)} types at m=2 ({len(types2 - types1)} of them absent at m=1); all slacks at m=1,2 are >= 0")
    for m in range(3, MMAX+1):
        cur = instances(sid, m); worst = None
        for (typ, kind, dx, dy), s in cur.items():
            px = per[typ[1][0]]; py = per[typ[1][1]]
            key = (typ, kind, star(dx, px), star(dy, py))
            assert key in base, ("no corresponding instance at m=2", sid, m, typ, dx, dy)
            s2 = base[key]
            if kind == 'a': assert s == s2, ("slack of a one-step instance depends on more than the type", typ, s, s2)
            else: assert s >= s2, ("not dominated", typ, m, dx, dy, s, s2)
        print(f"  m={m}: all {len(cur)} instances reduce to the stated m=2 instance (equal slack for steps, >= for jumps/C3)", flush=True)
print("REDUCTION TO m=2 CONFIRMED for m <=", MMAX)
