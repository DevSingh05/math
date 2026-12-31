#!/usr/bin/env python3
# Builds exact rational certificates for LCS(W_m, W_m^R) <= 22m+3 (one per staircase 4,5,6) and writes cert_W.json.
# Phi°(i,j) = F(i) + G(j) + c_R(o,o')  on sigma-points, with F,G the zone-wise linear tails with rates lam, mu.
# The correctors c_R are the minimal solution (longest-path potentials) of the difference constraints generated at m = 1,2,3.
from fractions import Fraction as Fr
import json
PX=["110","100110","100"]; PY=["001","011001","011"]
STAIRS={"4":[(0,0),(1,0),(1,1),(1,2),(2,2)],"5":[(0,0),(1,0),(1,1),(2,1),(2,2)],"6":[(0,0),(1,0),(2,0),(2,1),(2,2)]}
RATES={"4":([Fr(1,3),Fr(2,3),Fr(1,3)],[Fr(1,3),Fr(1,3),Fr(1,3)]),
       "5":([Fr(1,3),Fr(1,2),Fr(1,3)],[Fr(1,3),Fr(1,2),Fr(1,3)]),
       "6":([Fr(1,3),Fr(1,2),Fr(2,3)],[Fr(1,3),Fr(1,6),Fr(1,6)])}
def build(m):
    a=4*m+1; zb=[0,3*a,3*a+6*m,6*a+6*m]
    return "110"*a+"100110"*m+"100"*a, "001"*a+"011001"*m+"011"*a, zb
def zone_of(i,zb): return 0 if i<zb[1] else (1 if i<zb[2] else 2)
def tail(i,zb,rate): return sum(rate[k]*max(0,zb[k+1]-max(i,zb[k])) for k in range(3))
def node(i,j,zb,sig):
    n=zb[3]
    if i>=n or j>=n: return None
    a=zone_of(i,zb); b=zone_of(j,zb)
    if (a,b) not in sig: return None
    return (a,b,(i-zb[a])%len(PX[a]),(j-zb[b])%len(PY[b]))
def minimal_sigma_points(i,j,zb,sig):
    n=zb[3]
    if i>=n or j>=n: return []
    if (zone_of(i,zb),zone_of(j,zb)) in sig: return [(i,j)]
    a0=zone_of(i,zb); b0=zone_of(j,zb)
    c=[(max(i,zb[a]),max(j,zb[b])) for (a,b) in sig if a>=a0 and b>=b0]
    return sorted(set(p for p in c if not any(q!=p and q[0]<=p[0] and q[1]<=p[1] for q in c)))
def edges_for(m,sig,lam,mu,E):
    x,y,zb=build(m); n=zb[3]
    def FG(i,j): return tail(i,zb,lam)+tail(j,zb,mu)
    def add(p,q,w):
        if E.get((p,q)) is None or E[(p,q)]<w: E[(p,q)]=w
    for i in range(n):
        for j in range(n):
            p=node(i,j,zb,sig)
            if p is None: continue
            add(p,"Z",-FG(i,j))
            for (i2,j2) in ((i+1,j),(i,j+1)):
                q=node(i2,j2,zb,sig)
                if q is not None: add(p,q,FG(i2,j2)-FG(i,j))
            if x[i]==y[j]:
                qs=minimal_sigma_points(i+1,j+1,zb,sig)
                if not qs: add(p,"Z",1-FG(i,j))
                for (i2,j2) in qs: add(p,node(i2,j2,zb,sig),1+FG(i2,j2)-FG(i,j))
def longest_to_Z(E):
    nodes=set()
    for (p,q) in E: nodes.add(p); nodes.add(q)
    d={v:None for v in nodes}; d["Z"]=Fr(0)
    for it in range(len(nodes)+2):
        ch=False
        for (p,q),w in E.items():
            if d[q] is not None and (d[p] is None or d[q]+w>d[p]): d[p]=d[q]+w; ch=True
        if not ch: return d
    raise SystemExit("positive cycle: rates infeasible")
out={"PX":PX,"PY":PY,"stairs":{}}
for sid,sig in STAIRS.items():
    lam,mu=RATES[sid]; E={}
    for m in (1,2,3): edges_for(m,set(sig),lam,mu,E)
    d=longest_to_Z(E)
    c={ "%d,%d,%d,%d"%k : str(v) for k,v in d.items() if k!="Z"}
    const=3*(lam[0]+lam[2]+mu[0]+mu[2])+d[(0,0,0,0)]
    assert sum(lam[k]*w+mu[k]*w for k,w in zip(range(3),(12,6,12)))==22
    out["stairs"][sid]={"rects":sig,"lam":[str(v) for v in lam],"mu":[str(v) for v in mu],"c":c,"value_minus_22m":str(const)}
    print("staircase",sid,"Phi°(0,0) = 22m +",const,"; corrector entries:",len(c),"; denominators:",sorted(set(v.denominator for k,v in d.items())))
json.dump(out,open("cert_W.json","w"),indent=1)
