#!/usr/bin/env python3
"""Referee re-verification of the certificates, written from the statement of (C1)-(C3) in REPORT.md.
Exact rational arithmetic (fractions.Fraction).  Usage: recheck.py cert_W.json m1 m2 ...
"""
import json, sys, re
from fractions import Fraction as Q
from itertools import product

CERT = json.load(open(sys.argv[1]))
MS = [int(v) for v in sys.argv[2:]] or [1, 2, 3, 9]
ZX = ["110", "100110", "100"]          # zone words of x, from the theorem statement
EXPECT = {"4": [(0,0),(1,0),(1,1),(1,2),(2,2)],
          "5": [(0,0),(1,0),(1,1),(2,1),(2,2)],
          "6": [(0,0),(1,0),(2,0),(2,1),(2,2)]}

def word(m):
    a = 4*m+1
    x = ZX[0]*a + ZX[1]*m + ZX[2]*a
    y = x[::-1]
    assert len(x) == 30*m+6
    assert y == x.translate(str.maketrans("01", "10")), "reversal is not the complement"
    return x, y, [0, 3*a, 3*a+6*m, 6*a+6*m]

def zone(i, zb):
    for k in range(3):
        if zb[k] <= i < zb[k+1]: return k
    raise ValueError

PER = [3, 6, 3]

class Stair:
    def __init__(self, sid, m):
        st = CERT["stairs"][sid]
        self.sid, self.m = sid, m
        self.rects = [tuple(r) for r in st["rects"]]
        assert self.rects == EXPECT[sid], "staircase differs from the report"
        self.lam = [Q(v) for v in st["lam"]]; self.mu = [Q(v) for v in st["mu"]]
        assert all(v >= 0 for v in self.lam + self.mu)
        self.c = {tuple(int(t) for t in k.split(",")): Q(v) for k, v in st["c"].items()}
        self.x, self.y, self.zb = word(m)
        n = self.n = len(self.x)
        zb = self.zb
        self.zi = [zone(i, zb) for i in range(n)]
        # zone words of y must be the complements/reversals implied by y = x^R; offsets counted from zone start
        self.F = [Q(0)]*(n+1); self.G = [Q(0)]*(n+1)
        for i in range(n-1, -1, -1):
            self.F[i] = self.F[i+1] + self.lam[self.zi[i]]
            self.G[i] = self.G[i+1] + self.mu[self.zi[i]]
        rs = set(self.rects)
        self.P = {}
        for i in range(n):
            a = self.zi[i]
            for j in range(n):
                b = self.zi[j]
                if (a, b) in rs:
                    self.P[(i, j)] = self.F[i] + self.G[j] + self.c[(a, b, (i-zb[a]) % PER[a], (j-zb[b]) % PER[b])]
    def is_s(self, p): return p in self.P
    def minimal_above(self, u, v, brute=False):
        """minimal elements of { s-points >= (u,v) }"""
        n = self.n
        if u >= n or v >= n: return []
        if brute:
            up = [p for p in self.P if p[0] >= u and p[1] >= v]
        else:
            # each rectangle of s contributes at most its least point >= (u,v)
            up = []
            for (a, b) in self.rects:
                if u < self.zb[a+1] and v < self.zb[b+1]:
                    up.append((max(u, self.zb[a]), max(v, self.zb[b])))
        return sorted(p for p in up if not any(q != p and q[0] <= p[0] and q[1] <= p[1] for q in up))

def check(sid, m, brute=False, collect=None):
    S = Stair(sid, m); P = S.P; x, y, n, zb = S.x, S.y, S.n, S.zb
    cnt = {"C1": 0, "C2": 0, "C3a": 0, "C3b": 0}; fails = []
    slack = {"C1": None, "C2": None, "C3a": None, "C3b": None}
    def rec(kind, val, sig):
        cnt[kind] += 1
        if slack[kind] is None or val < slack[kind]: slack[kind] = val
        if val < 0: fails.append((kind, sig, val))
        if collect is not None:
            d = collect.setdefault(sig, [val, val, 0]); d[0] = min(d[0], val); d[1] = max(d[1], val); d[2] += 1
    for (i, j), v in P.items():
        a, b = S.zi[i], S.zi[j]
        o, o2 = (i-zb[a]) % PER[a], (j-zb[b]) % PER[b]
        ex, ey = (zb[a+1]-i == 1), (zb[b+1]-j == 1)
        rec("C3a", v, ("C3a", sid, a, b, o, o2, ex, ey))
        if (i+1, j) in P: rec("C1", v - P[(i+1, j)], ("C1i", sid, a, b, o, o2, ex))
        if (i, j+1) in P: rec("C1", v - P[(i, j+1)], ("C1j", sid, a, b, o, o2, ey))
        if x[i] == y[j]:
            mins = S.minimal_above(i+1, j+1, brute)
            if not mins:
                rec("C3b", v - 1, ("C3b", sid, a, b, o, o2, ex, ey))
            for q in mins:
                loc = (q == (i+1, j+1))
                rec("C2", v - 1 - P[q], ("C2loc" if loc else "C2far", sid, a, b, o, o2, ex, ey, S.zi[q[0]], S.zi[q[1]],
                                           q[0]-zb[S.zi[q[0]]], q[1]-zb[S.zi[q[1]]]) if not loc else
                                          ("C2loc", sid, a, b, o, o2, ex, ey))
    return S, cnt, slack, fails

if __name__ == "__main__":
    allok = True
    for sid in ("4", "5", "6"):
        for m in MS:
            S, cnt, slack, fails = check(sid, m, brute=(m <= 2))
            if m <= 2:   # cross-check the fast minimal-point routine against the definition
                S2, cnt2, slack2, fails2 = check(sid, m, brute=False)
                assert (cnt, slack, fails) == (cnt2, slack2, fails2)
            p00 = S.P[(0, 0)]
            ok = not fails
            allok &= ok
            print(f"s{sid} m={m} n={S.n} s-points={len(S.P)} checked={cnt} min slack={ {k:str(v) for k,v in slack.items()} } "
                  f"P(0,0)-22m={p00-22*m}  {'OK' if ok else 'FAIL '+str(fails[:5])}")
    print("ALL OK" if allok else "FAILURES")
