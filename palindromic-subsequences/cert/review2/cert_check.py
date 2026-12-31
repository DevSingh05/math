#!/usr/bin/env python3
# Referee's independent check of the dual certificate, reading rates and tables from the paper's tables.tex.
# All numbers are scaled by 6 and kept as integers.
import re, sys
from fractions import Fraction as Fr
TEX = sys.argv[1]; MMAX = int(sys.argv[2]); BRUTE = int(sys.argv[3]) if len(sys.argv) > 3 else 2

def tex2fr(s):
    s = s.strip().strip('$').strip()
    neg = s.startswith('-'); s = s.lstrip('-')
    m = re.fullmatch(r'\\tfrac\{(\d+)\}\{(\d+)\}', s)
    v = Fr(int(m.group(1)), int(m.group(2))) if m else Fr(int(s))
    return -v if neg else v

def parse(tex):
    out = {}
    parts = re.split(r'\\subsection\*\{Staircase \$\\sigma_(\d)\$\}', open(tex).read())
    for k in range(1, len(parts), 2):
        sid = int(parts[k]); body = parts[k+1]
        lam = re.search(r'\\lambda=\(([^)]*)\)', body).group(1); mu = re.search(r'\\mu=\(([^)]*)\)', body).group(1)
        lam = [tex2fr(t) for t in re.findall(r'\\tfrac\{\d+\}\{\d+\}|-?\d+', lam)]
        mu = [tex2fr(t) for t in re.findall(r'\\tfrac\{\d+\}\{\d+\}|-?\d+', mu)]
        p00 = re.search(r'P\(0,0\)=22m\+(\\tfrac\{\d+\}\{\d+\}|\d+)', body).group(1)
        tabs = []
        for tm in re.finditer(r'\$c_\{([AMB])([AMB])\'\}\$([^\n]*)\\\\\\hline\n(.*?)\\end\{tabular\}', body, re.S):
            zx, zy = tm.group(1), tm.group(2)
            ncols = len(tm.group(3).split('&')) - 1
            rows = []
            for ln in tm.group(4).strip().split('\n'):
                cells = ln.rstrip('\\').split('&')
                assert int(cells[0]) == len(rows)
                r = [tex2fr(c) for c in cells[1:]]; assert len(r) == ncols
                rows.append(r)
            tabs.append((zx, zy, rows))
        out[sid] = (lam, mu, tex2fr(p00), tabs)
    return out

CERT = parse(TEX)
PER = {'A': 3, 'M': 6, 'B': 3}; ZI = {'A': 0, 'M': 1, 'B': 2}
EXPECT = {4: ['AA','MA','MM','MB','BB'], 5: ['AA','MA','MM','BM','BB'], 6: ['AA','MA','BA','BM','BB']}

def check(sid, m, brute):
    lam, mu, p00, tabs = CERT[sid]
    assert [zx+zy for zx,zy,_ in tabs] == EXPECT[sid], "rectangles of the staircase differ from Section 2.2"
    for zx, zy, rows in tabs: assert len(rows) == PER[zx] and all(len(r) == PER[zy] for r in rows)
    x = [int(c) for c in '110'*(4*m+1) + '100110'*m + '100'*(4*m+1)]; n = len(x); y = x[::-1]
    assert n == 30*m+6 and all(y[k] == 1-x[k] for k in range(n))
    s = ''.join(map(str,x)); assert '000' not in s and '111' not in s
    zs = [0, 12*m+3, 18*m+3, n]                       # zone starts
    zone = [0]*(12*m+3) + [1]*(6*m) + [2]*(12*m+3)
    per = [3, 6, 3]
    off = [(k - zs[zone[k]]) % per[zone[k]] for k in range(n)]
    L6 = [int(v*6) for v in lam]; M6 = [int(v*6) for v in mu]
    assert all(v*6 == int(v*6) for v in lam+mu)
    F = [0]*(n+1); G = [0]*(n+1)
    for k in range(n-1, -1, -1): F[k] = F[k+1] + L6[zone[k]]; G[k] = G[k+1] + M6[zone[k]]
    tab = {}                                          # (zx,zy) -> table*6
    for zx, zy, rows in tabs:
        for r in rows:
            for v in r: assert (v*6).denominator == 1
        tab[(ZI[zx], ZI[zy])] = [[int(v*6) for v in r] for r in rows]
    rects = [(ZI[zx], ZI[zy]) for zx, zy, _ in tabs]
    # staircase sanity: consecutive rectangles are right/upper neighbours, from (A,A') to (B,B')
    assert rects[0] == (0,0) and rects[-1] == (2,2)
    for (a,b),(c,d) in zip(rects, rects[1:]): assert (c-a, d-b) in ((1,0),(0,1))
    rs = set(rects)
    def isp(i, j): return 0 <= i < n and 0 <= j < n and (zone[i], zone[j]) in rs
    def P(i, j): return F[i] + G[j] + tab[(zone[i], zone[j])][off[i]][off[j]]
    nC1 = nC2 = nC3 = 0; minslack = 10**9; tight = 0
    for i in range(n):
        for j in range(n):
            if not isp(i, j): continue
            p = P(i, j)
            if p < 0: return f"C3 P<0 at {(i,j)}"
            # C1
            for (di, dj) in ((1,0),(0,1)):
                if isp(i+di, j+dj):
                    nC1 += 1; sl = p - P(i+di, j+dj)
                    if sl < 0: return f"C1 fails at {(i,j)}->{(i+di,j+dj)} slack {Fr(sl,6)}"
                    minslack = min(minslack, sl)
            if x[i] != y[j]: continue
            # minimal sigma-points >= (i+1,j+1): corners of (rectangle ∩ quadrant)
            cand = []
            for (a, b) in rects:
                ci, cj = max(i+1, zs[a]), max(j+1, zs[b])
                if ci < zs[a+1] and cj < zs[b+1]: cand.append((ci, cj))
            mins = [q for q in cand if not any(r != q and r[0] <= q[0] and r[1] <= q[1] for r in cand)]
            if brute:
                pts = [(u, v) for u in range(i+1, n) for v in range(j+1, n) if (zone[u], zone[v]) in rs]
                bm = [q for q in pts if not any(r != q and r[0] <= q[0] and r[1] <= q[1] for r in pts)] if len(pts) < 4000 else None
                if bm is None:   # cheaper exact computation of minimal elements
                    best = {}
                    for (u, v) in pts:
                        if u not in best or v < best[u]: best[u] = v
                    bm = []; cur = 10**9
                    for u in sorted(best):
                        if best[u] < cur: bm.append((u, best[u])); cur = best[u]
                assert sorted(bm) == sorted(mins), (i, j, bm, mins)
            if mins:
                for q in mins:
                    nC2 += 1; sl = p - 6 - P(*q)
                    if sl < 0: return f"C2 fails at c={(i,j)} q={q} slack {Fr(sl,6)}"
                    minslack = min(minslack, sl); tight += (sl == 0)
            else:
                nC3 += 1
                if p < 6: return f"C3 fails at c={(i,j)} P={Fr(p,6)}"
    p0 = Fr(P(0, 0), 6)
    if p0 != 22*m + p00: return f"P(0,0)={p0} differs from stated 22m+{p00}"
    return f"ok  P(0,0)={p0}  C1:{nC1} C2:{nC2} C3:{nC3} instances, min slack {Fr(minslack,6)}"

bad = 0
for sid in (4, 5, 6):
    lam, mu, p00, tabs = CERT[sid]
    tot = 12*lam[0]+6*lam[1]+12*lam[2]+12*mu[0]+6*mu[1]+12*mu[2]
    print(f"sigma_{sid}: lambda={[str(v) for v in lam]} mu={[str(v) for v in mu]} rate sum per period = {tot}; stated P(0,0)=22m+{p00}")
    assert tot == 22
    for m in range(1, MMAX+1):
        r = check(sid, m, m <= BRUTE)
        if not r.startswith("ok"): bad += 1
        print(f"  m={m:2d}: {r}", flush=True)
print("ALL CERTIFICATE INEQUALITIES HOLD" if not bad else f"{bad} FAILURES")
