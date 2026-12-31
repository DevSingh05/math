#!/usr/bin/env python3
"""Nerve of the restricted 11-line partition (Remark 5.2) vs Walkup's 11-vertex RP^3 (Lutz's file RP3)."""
import sys, re, itertools
from collections import Counter
sys.path.insert(0, '.')
import ref_rp4
V, names = ref_rp4.vectors_paper()
x0 = (7, -3, -3, -3, -3, 5)
vals = [abs(ref_rp4.dot(x0, v)) for v in V]
W = [v for v, a in zip(V, vals) if a != max(vals)]
A = set()
for i in range(11):
    rays, _ = ref_rp4.cell_rays(W, i, [(1,) * 6, x0])
    for r in rays:
        vv = [abs(ref_rp4.dot(r, v)) for v in W]
        A.add(frozenset(j for j in range(11) if vv[j] == max(vv)))
txt = open(sys.argv[1]).read(); body = txt[txt.index('RP^3=') + 5:]
B = {frozenset(int(x) - 1 for x in re.findall(r'\d+', m)) for m in re.findall(r'\[([\d,\s]+)\]', body)}
print(len(A), len(B), Counter(map(len, A)), Counter(map(len, B)))
def faces(F, k): return {frozenset(c) for f in F for c in itertools.combinations(sorted(f), k)}
dA = Counter(v for f in A for v in f); dB = Counter(v for f in B for v in f)
print("degrees", sorted(Counter(dA.values()).items()), sorted(Counter(dB.values()).items()))
EA, EB = faces(A, 2), faces(B, 2); TA, TB = faces(A, 3), faces(B, 3)
cnt = 0
def bt(pos, phi, used):
    global cnt
    if pos == 11:
        cnt += ({frozenset(phi[v] for v in f) for f in A} == B); return
    for w in range(11):
        if w in used or dB[w] != dA[pos]: continue
        if any((frozenset((x, pos)) in EA) != (frozenset((phi[x], w)) in EB) for x in range(pos)): continue
        if any((frozenset((x, y, pos)) in TA) != (frozenset((phi[x], phi[y], w)) in TB) for x, y in itertools.combinations(range(pos), 2)): continue
        phi[pos] = w; used.add(w); bt(pos + 1, phi, used); used.discard(w); del phi[pos]
bt(0, {}, set())
print("isomorphisms restricted nerve -> Walkup RP^3_11:", cnt)
