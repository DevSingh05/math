#!/usr/bin/env python3
"""Is the boundary complex of conv(+-a) mod antipodes (16-cover of RP^4) isomorphic to the 16-vertex
triangulation of RP^4 distributed by F. H. Lutz (file RP4 of his 'manifold page')?  Exact backtracking."""
import sys, re, itertools
from collections import Counter
sys.path.insert(0, '.')
import ref_rp4

def facets_mine():
    V, names = ref_rp4.vectors_paper()
    F = set()
    for i in range(16):
        rays, _ = ref_rp4.cell_rays(V, i, [(1,) * 6])
        for r in rays:
            vals = [abs(ref_rp4.dot(r, v)) for v in V]
            mx = max(vals)
            F.add(frozenset(j for j in range(16) if vals[j] == mx))
    return F, names

def facets_lutz(path):
    txt = open(path).read()
    body = txt[txt.index('RP^4=') + 5:]
    F = {frozenset(int(x) - 1 for x in m.split(',')) for m in re.findall(r'\[(\d+(?:,\d+)*)\]', body)}
    return F

def faces(F, k):
    return {frozenset(c) for f in F for c in itertools.combinations(sorted(f), k)}

def invariants(F):
    deg = Counter(v for f in F for v in f)
    return deg

A, names = facets_mine()
B = facets_lutz(sys.argv[1])
print("mine: facets", len(A), "sizes", Counter(map(len, A)), "f-vector", [len(faces(A, k)) for k in range(1, 6)])
print("Lutz: facets", len(B), "sizes", Counter(map(len, B)), "f-vector", [len(faces(B, k)) for k in range(1, 6)])
dA, dB = invariants(A), invariants(B)
print("vertex facet-degrees mine:", sorted(Counter(dA.values()).items()), " Lutz:", sorted(Counter(dB.values()).items()))
TA = {k: faces(A, k) for k in (3, 4)}; TB = {k: faces(B, k) for k in (3, 4)}
order = sorted(range(16), key=lambda v: (dA[v], v))
count = 0; first = None
def bt(pos, phi, used):
    global count, first
    if pos == 16:
        if {frozenset(phi[v] for v in f) for f in A} == B:
            count += 1
            if first is None: first = dict(phi)
        return
    v = order[pos]
    for w in range(16):
        if w in used or dB[w] != dA[v]:
            continue
        phi[v] = w
        ok = True
        prev = order[:pos]
        for x, y in itertools.combinations(prev, 2):
            if (frozenset((x, y, v)) in TA[3]) != (frozenset((phi[x], phi[y], w)) in TB[3]):
                ok = False; break
        if ok:
            for x, y, z in itertools.combinations(prev, 3):
                if (frozenset((x, y, z, v)) in TA[4]) != (frozenset((phi[x], phi[y], phi[z], w)) in TB[4]):
                    ok = False; break
        if ok:
            used.add(w); bt(pos + 1, phi, used); used.discard(w)
        del phi[v]
bt(0, {}, set())
print("number of isomorphisms mine -> Lutz:", count)
if first:
    print("one isomorphism (my label -> Lutz vertex, 1-based):", {str(names[v]): first[v] + 1 for v in range(16)})
