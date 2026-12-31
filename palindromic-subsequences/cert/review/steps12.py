#!/usr/bin/env python3
"""Referee tests of Step 1 and Step 2 by brute force.
Step 1: V_s for all six staircases by DP; max_s V_s == LCS(x,y); transposed staircases have equal V_s.
Step 2: on s-points, the set reachable from p by monotone unit steps inside the s-points equals {s-points >= p} (m=1)."""
import sys
from itertools import permutations
def word(m):
    a=4*m+1; x="110"*a+"100110"*m+"100"*a; return x, x[::-1], [0,3*a,3*a+6*m,6*a+6*m]
def zone(i,zb): return 0 if i<zb[1] else (1 if i<zb[2] else 2)
def staircases():
    out=[]
    for steps in sorted(set(permutations("RRUU"))):
        p=(0,0); s=[p]
        for t in steps:
            p=(p[0]+1,p[1]) if t=="R" else (p[0],p[1]+1); s.append(p)
        out.append(("".join(steps),s))
    return out
def V(x,y,zb,rects):
    n=len(x); rs=set(rects); z=[zone(i,zb) for i in range(n)]
    prev=[0]*(n+1)
    for i in range(n-1,-1,-1):
        cur=[0]*(n+1)
        for j in range(n-1,-1,-1):
            v=prev[j] if prev[j]>cur[j+1] else cur[j+1]
            if x[i]==y[j] and (z[i],z[j]) in rs and prev[j+1]+1>v: v=prev[j+1]+1
            cur[j]=v
        prev=cur
    return prev[0]
ST=staircases(); assert len(ST)==6
allr=[(a,b) for a in range(3) for b in range(3)]
ok=True
for m in range(1,9):
    x,y,zb=word(m); n=len(x)
    assert all(x[j]==y[i] for i in range(n) for j in range(n) if x[i]==y[j])  # transposition keeps matches
    vs={name:V(x,y,zb,s) for name,s in ST}
    L=V(x,y,zb,allr)
    tr={name:name.translate(str.maketrans("RU","UR")) for name,_ in ST}
    sym=all(vs[k]==vs[tr[k]] for k in vs)
    print(f"m={m} LCS={L} (22m+3={22*m+3}) V_s-22m:", {k:v-22*m for k,v in vs.items()}, "max ok" if max(vs.values())==L else "MAX FAIL", "sym ok" if sym else "SYM FAIL")
    ok&= max(vs.values())==L and sym and L==22*m+3
# Step 2 path claim, m=1, all six staircases
x,y,zb=word(1); n=len(x); z=[zone(i,zb) for i in range(n)]
for name,s in ST:
    rs=set(s); pts=[(i,j) for i in range(n) for j in range(n) if (z[i],z[j]) in rs]; P=set(pts)
    reach={}
    for p in sorted(pts,reverse=True):
        r={p}
        for q in ((p[0]+1,p[1]),(p[0],p[1]+1)):
            if q in P: r|=reach[q]
        reach[p]=r
    for p in pts:
        up={q for q in pts if q[0]>=p[0] and q[1]>=p[1]}
        if up!=reach[p]: ok=False; print("PATH FAIL",name,p); break
    else: print("staircase",name,": monotone unit-step connectivity of comparable s-points holds (m=1,",len(pts),"points)")
print("STEPS 1-2 OK" if ok else "FAIL")
