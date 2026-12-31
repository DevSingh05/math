#!/usr/bin/env python3
"""Independent verification of the certificates in cert_W.json.

For x = W_m = (110)^(4m+1) (100110)^m (100)^(4m+1) and y = reverse(x) (= complement of x), and each staircase
sigma in {4,5,6}, let Phi0(i,j) = F(i) + G(j) + c_R(offsets) on sigma-points.  We check, in exact integer arithmetic
(everything multiplied by 6):

 PART 1 (structural conditions used in the all-m proof), for every m in M1:
   (C1) Phi0(p) >= Phi0(p')            for sigma-points p, p' = p+(1,0) or p+(0,1);
   (C2) Phi0(i,j) >= 1 + Phi0(q)       for every matching sigma-cell (i,j) and every minimal sigma-point q >= (i+1,j+1);
   (C3) Phi0 >= 0, and Phi0(i,j) >= 1  for a matching sigma-cell with no sigma-point >= (i+1,j+1).
 PART 2 (direct Bellman check, no structure used), for every m in M2:
   Phi(i,j) := max(0, max of Phi0 over sigma-points >= (i,j));  check Phi(i,j) >= 1 + Phi(i+1,j+1) on matching sigma-cells,
   so that V_sigma <= Phi(0,0); check floor(Phi(0,0)) <= 22m+3; compare with the true restricted optimum V_sigma and
   with LCS(x,y) computed by plain dynamic programming (must equal 22m+3).
"""
import json,sys
from fractions import Fraction as Fr
C=json.load(open(sys.argv[1] if len(sys.argv)>1 else "cert_W.json"))
M2=range(1,int(sys.argv[2])+1 if len(sys.argv)>2 else 9); M1=range(1,int(sys.argv[3])+1 if len(sys.argv)>3 else 7)
PX,PY=C["PX"],C["PY"]; S=6
def words(m):
    a=4*m+1; x=PX[0]*a+PX[1]*m+PX[2]*a; y=PY[0]*a+PY[1]*m+PY[2]*a
    assert y==x[::-1] and y=="".join("1" if ch=="0" else "0" for ch in x) and "000" not in x and "111" not in x
    return x,y,[0,3*a,3*a+6*m,6*a+6*m]
def zone(i,zb): return 0 if i<zb[1] else (1 if i<zb[2] else 2)
def phi0_table(m,st):
    x,y,zb=words(m); n=zb[3]; sig=set(map(tuple,st["rects"]))
    lam=[int(Fr(v)*S) for v in st["lam"]]; mu=[int(Fr(v)*S) for v in st["mu"]]
    assert all(Fr(v)*S==int(Fr(v)*S) and Fr(v)>=0 for v in st["lam"]+st["mu"])
    c={tuple(map(int,k.split(","))):Fr(v)*S for k,v in st["c"].items()}
    assert all(v.denominator==1 for v in c.values()); c={k:int(v) for k,v in c.items()}
    F=[0]*(n+1); G=[0]*(n+1)
    for i in range(n-1,-1,-1): F[i]=F[i+1]+lam[zone(i,zb)]; G[i]=G[i+1]+mu[zone(i,zb)]
    P=[[None]*n for _ in range(n)]
    for i in range(n):
        a=zone(i,zb)
        for j in range(n):
            b=zone(j,zb)
            if (a,b) in sig: P[i][j]=F[i]+G[j]+c[(a,b,(i-zb[a])%len(PX[a]),(j-zb[b])%len(PY[b]))]
    return x,y,zb,n,sig,P
def part1(m,st):
    x,y,zb,n,sig,P=phi0_table(m,st); cnt=0
    spts=[(i,j) for i in range(n) for j in range(n) if P[i][j] is not None]
    for (i,j) in spts:
        v=P[i][j]; assert v>=0; cnt+=1
        if i+1<n and P[i+1][j] is not None: assert v>=P[i+1][j]; cnt+=1
        if j+1<n and P[i][j+1] is not None: assert v>=P[i][j+1]; cnt+=1
        if x[i]==y[j]:
            if i+1<n and j+1<n and P[i+1][j+1] is not None: assert v>=S+P[i+1][j+1]; cnt+=1
            else:
                up=[(a,b) for (a,b) in spts if a>=i+1 and b>=j+1]
                mins=[p for p in up if not any(q!=p and q[0]<=p[0] and q[1]<=p[1] for q in up)]
                if not mins: assert v>=S
                for (a,b) in mins: assert v>=S+P[a][b]
                cnt+=max(1,len(mins))
    return cnt
def part2(m,st):
    x,y,zb,n,sig,P=phi0_table(m,st)
    Phi=[[0]*(n+1) for _ in range(n+1)]
    for i in range(n-1,-1,-1):
        for j in range(n-1,-1,-1):
            v=max(Phi[i+1][j],Phi[i][j+1])
            if P[i][j] is not None and P[i][j]>v: v=P[i][j]
            Phi[i][j]=v
    V=[[0]*(n+1) for _ in range(n+1)]
    for i in range(n-1,-1,-1):
        a=zone(i,zb)
        for j in range(n-1,-1,-1):
            v=max(V[i+1][j],V[i][j+1])
            if x[i]==y[j] and (a,zone(j,zb)) in sig:
                assert Phi[i][j]>=S+Phi[i+1][j+1]
                v=max(v,V[i+1][j+1]+1)
            V[i][j]=v
            assert S*v<=Phi[i][j]
    return Fr(Phi[0][0],S),V[0][0]
def lcs(x,y):
    prev=[0]*(len(y)+1)
    for ch in x:
        cur=[0]*(len(y)+1)
        for j,d in enumerate(y): cur[j+1]=prev[j]+1 if ch==d else max(prev[j+1],cur[j])
        prev=cur
    return prev[-1]
tot=0
for sid,st in C["stairs"].items():
    for m in M1: tot+=part1(m,st)
print("PART 1 ok: conditions (C1)-(C3) hold for m in",list(M1),"-",tot,"inequalities checked")
for m in M2:
    x,y,zb=words(m); L=lcs(x,y); res=[]
    for sid,st in C["stairs"].items():
        bound,V=part2(m,st); assert bound<=22*m+Fr(7,2) and V<=22*m+3; res.append((sid,str(bound-22*m),V-22*m))
    assert L==22*m+3
    print(f"PART 2 ok: m={m} n={len(x)} LCS(x,x^R)={L}=22m+3; (staircase, certificate value-22m, true restricted optimum-22m): {res}")
print("ALL CHECKS PASSED")
