#!/usr/bin/env python3
"""Mechanical confirmation of Step 4 (domination): every instance of (C1)-(C3) at m = 3..MMAX has the same "type" as an
instance at m = 1 or 2 and a slack at least as large as the smallest slack of that type at m <= 2.
Type = (condition, rectangle and offsets of the point, flags dx==1, dy==1, rectangle and offsets of the second point)."""
import sys,json
from fractions import Fraction as Fr
C=json.load(open("cert_W.json")); PX,PY=C["PX"],C["PY"]; S=6
MMAX=int(sys.argv[1]) if len(sys.argv)>1 else 8
def setup(m,st):
    a=4*m+1; x=PX[0]*a+PX[1]*m+PX[2]*a; y=PY[0]*a+PY[1]*m+PY[2]*a; zb=[0,3*a,3*a+6*m,6*a+6*m]; n=zb[3]
    zone=lambda i: 0 if i<zb[1] else (1 if i<zb[2] else 2)
    sig=set(map(tuple,st["rects"])); lam=[int(Fr(v)*S) for v in st["lam"]]; mu=[int(Fr(v)*S) for v in st["mu"]]
    c={tuple(map(int,k.split(","))):int(Fr(v)*S) for k,v in st["c"].items()}
    F=[0]*(n+1); G=[0]*(n+1)
    for i in range(n-1,-1,-1): F[i]=F[i+1]+lam[zone(i)]; G[i]=G[i+1]+mu[zone(i)]
    def info(i,j):
        if i>=n or j>=n: return None
        A,B=zone(i),zone(j)
        if (A,B) not in sig: return None
        o=(i-zb[A])%len(PX[A]); o2=(j-zb[B])%len(PY[B])
        return (A,B,o,o2), F[i]+G[j]+c[(A,B,o,o2)], (zb[A+1]-i==1, zb[B+1]-j==1)
    return x,y,zb,n,sig,info
def instances(m,st):
    x,y,zb,n,sig,info=setup(m,st)
    for i in range(n):
        for j in range(n):
            r=info(i,j)
            if r is None: continue
            key,v,fl=r
            yield ("C3a",key,fl,None), v
            for nm,(i2,j2) in (("C1x",(i+1,j)),("C1y",(i,j+1))):
                r2=info(i2,j2)
                if r2: yield (nm,key,fl,r2[0]), v-r2[1]
            if x[i]==y[j]:
                r2=info(i+1,j+1)
                if r2: yield ("C2",key,fl,r2[0]), v-S-r2[1]
                else:
                    cands=[(max(i+1,zb[A]),max(j+1,zb[B])) for (A,B) in sig if i+1<n and j+1<n and zb[A+1]>i+1 and zb[B+1]>j+1]
                    mins=[p for p in cands if not any(q!=p and q[0]<=p[0] and q[1]<=p[1] for q in cands)]
                    if not mins: yield ("C3b",key,fl,None), v-S
                    for (i2,j2) in set(mins): yield ("C2j",key,fl,info(i2,j2)[0]), v-S-info(i2,j2)[1]
for sid,st in C["stairs"].items():
    base={}
    for m in (1,2):
        for k,s in instances(m,st):
            assert s>=0,(sid,m,k,s)
            if k not in base or s<base[k]: base[k]=s
    for m in range(3,MMAX+1):
        nk=0
        for k,s in instances(m,st):
            assert k in base,("new type at m",m,k)
            assert s>=base[k],("not dominated",m,k,s,base[k]); nk+=1
        print(f"staircase {sid}: m={m}: all {nk} instances have a type present at m<=2 and slack >= the minimum there",flush=True)
    print(f"staircase {sid}: {len(base)} instance types; minimum slack over all types at m<=2 = {Fr(min(base.values()),S)}")
print("DOMINATION CHECK PASSED")
