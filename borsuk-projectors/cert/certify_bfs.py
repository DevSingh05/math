#!/usr/bin/env python3
"""Exact certificate, second method (graph search), for larger configurations.

Same statement as certify.py: for the cells  C_i = { y : l_i(y) >= |l_j(y)| for all j }  of a weighted
nearest-line partition, all nonzero u, v in C_i have <u,v> > 0.  Pure Python integers / Fractions only.

Extreme rays are enumerated by walking the edge graph of the bounded polytope Q_i = C_i ∩ {l_i = 1}:
  * an exact starting vertex is found by sliding from the point dual to l_i along faces;
  * from each vertex r with tight set T(r), every 4-subset S of T(r) (dim n = 6: (n-2)-subsets in general)
    for which the n-1 rows N_S, l_i are independent gives the unique direction d with N_S d = 0, l_i(d) = 0;
    if r + t d stays feasible for small t > 0 (or t < 0) the other end of that segment is the neighbouring
    vertex.  Every edge of Q_i at r arises this way (choose n-2 independent inequalities tight on the edge).
  * The graph of a polytope is connected, so the search finds every vertex; termination proves the list
    is closed under adjacency, hence complete.
Then every pair of extreme rays is checked to have positive inner product.
"""
import sys, itertools, json, time
from fractions import Fraction
from math import gcd
from certify import det, cross, rank, config_R4, config_R5

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def prim(v):
    g=0
    for x in v: g=gcd(g,x)
    return tuple(x//g for x in v)

def solve_G(G,b):
    n=len(G); M=[[Fraction(x) for x in G[r]]+[Fraction(b[r])] for r in range(n)]
    for c in range(n):
        p=next(i for i in range(c,n) if M[i][c]!=0)
        M[c],M[p]=M[p],M[c]
        M[c]=[x/M[c][c] for x in M[c]]
        for i in range(n):
            if i!=c and M[i][c]!=0:
                f=M[i][c]; M[i]=[x-f*y for x,y in zip(M[i],M[c])]
    return [M[r][n] for r in range(n)]

def nullvec(rows,n):
    """a nonzero rational vector d with rows.d = 0 (rows may be dependent); None if only zero"""
    M=[[Fraction(x) for x in r] for r in rows]; piv=[]; rk=0
    for c in range(n):
        p=next((i for i in range(rk,len(M)) if M[i][c]!=0),None)
        if p is None: continue
        M[rk],M[p]=M[p],M[rk]
        M[rk]=[x/M[rk][c] for x in M[rk]]
        for i in range(len(M)):
            if i!=rk and M[i][c]!=0:
                f=M[i][c]; M[i]=[x-f*y for x,y in zip(M[i],M[rk])]
        piv.append(c); rk+=1
    free=[c for c in range(n) if c not in piv]
    if not free: return None
    f=free[0]; d=[Fraction(0)]*n; d[f]=Fraction(1)
    for r,c in enumerate(piv): d[c]=-M[r][f]
    return d

def to_int(v):
    L=1
    for x in v: L=L*x.denominator//gcd(L,x.denominator)
    return prim([int(x*L) for x in v])

def seed_vertex(N,li,G):
    n=len(li)
    p=solve_G(G,li)                      # the vector a_i in coordinates
    s=dot(li,p); assert s>0
    p=[x/s for x in p]
    assert all(dot(nv,p)>=0 for nv in N), "a_i does not lie in its own cell"
    while True:
        T=[j for j,nv in enumerate(N) if dot(nv,p)==0]
        d=nullvec([N[j] for j in T]+[li],n)
        if d is None: return to_int(p)
        best=None
        for j,nv in enumerate(N):
            nd=dot(nv,d)
            if nd<0:
                t=dot(nv,p)/(-nd)
                if best is None or t<best: best=t
        if best is None:
            d=[-x for x in d]
            for j,nv in enumerate(N):
                nd=dot(nv,d)
                if nd<0:
                    t=dot(nv,p)/(-nd)
                    if best is None or t<best: best=t
            assert best is not None, "unbounded cell"
        p=[x+best*y for x,y in zip(p,d)]

def cell_rays_bfs(L,i,G):
    n=len(L[0]); li=L[i]; N=[]
    for j in range(len(L)):
        if j==i: continue
        N.append([a-b for a,b in zip(li,L[j])]); N.append([a+b for a,b in zip(li,L[j])])
    assert rank(N)==n, "cone not pointed"
    r0=seed_vertex(N,li,G)
    assert all(dot(nv,r0)>=0 for nv in N) and dot(li,r0)>0
    seen={r0}; queue=[r0]; maxT=0
    while queue:
        r=queue.pop()
        vals=[dot(nv,r) for nv in N]
        T=[j for j,v in enumerate(vals) if v==0]
        assert rank([N[j] for j in T])==n-1, "not a vertex"
        maxT=max(maxT,len(T))
        for S in itertools.combinations(T,n-2):
            d=cross([N[j] for j in S]+[li],n)
            if not any(d): continue
            nds=[dot(nv,d) for nv in N]
            for sgn in (1,-1):
                if any(sgn*nds[j]<0 for j in T): continue       # leaves the cell immediately
                # largest t >= 0 with vals + t*sgn*nds >= 0 ; t = vals[j]/(-sgn*nds[j]) minimal
                bn=None; bd=None
                for j,v in enumerate(vals):
                    q=-sgn*nds[j]
                    if q>0 and (bn is None or v*bd<bn*q): bn,bd=v,q
                assert bn is not None, "unbounded edge"
                if bn==0: continue
                r2=prim([bd*x+bn*sgn*y for x,y in zip(r,d)])
                if r2 not in seen:
                    seen.add(r2); queue.append(r2)
    R=sorted(seen)
    for r in R: assert all(dot(nv,r)>=0 for nv in N) and dot(li,r)>0
    return R,maxT

def certify(L,G,cells=None,verbose=True):
    n=len(L[0]); K=len(L); worst=None; total=0
    for i in (range(K) if cells is None else cells):
        t0=time.time()
        R,maxT=cell_rays_bfs(L,i,G)
        GR=[[sum(G[a][b]*r[b] for b in range(n)) for a in range(n)] for r in R]
        nr=[dot(r,g) for r,g in zip(R,GR)]
        cmin=None
        for a in range(len(R)):
            ga=GR[a]
            for b in range(a+1,len(R)):
                p=dot(ga,R[b])
                if p<=0:
                    print("FAIL: cell",i,"rays",R[a],R[b],"inner product",p); return None
                c2=Fraction(p*p,nr[a]*nr[b])
                if cmin is None or c2<cmin: cmin=c2
        total+=len(R)
        if verbose: print(f"cell {i:2d}: {len(R):4d} extreme rays (max tight set {maxT}), min cos^2 = {cmin if len(str(cmin))<40 else "(long fraction)"} ~ cos {float(cmin)**0.5:.6f}  [{time.time()-t0:.1f}s]",flush=True)
        if worst is None or cmin<worst: worst=cmin
    print(f"PASS: {K if cells is None else len(cells)} cells of K={K} in dimension n={n}; {total} extreme rays in all; "
          f"min cos^2 = {worst if len(str(worst))<60 else float(worst)} (cos ~ {float(worst)**0.5:.6f}); max squared diameter of a part = {2-2*worst if len(str(worst))<60 else float(2-2*worst)} < 2")
    return worst

def sumzero(vecs):
    m=len(vecs[0]); n=m-1
    B=[[int(j==c)-int(c==m-1) for c in range(m)] for j in range(n)]
    L=[[sum(v[c]*B[j][c] for c in range(m)) for j in range(n)] for v in vecs]
    G=[[sum(B[a][c]*B[b][c] for c in range(m)) for b in range(n)] for a in range(n)]
    return L,G

def config_R6_S7(p,q):
    """sum-zero hyperplane of R^7: 7 vectors p(7e_i - 1), 35 vectors q(4*1_S - 3*1_{S^c}), |S| = 3"""
    vecs=[]
    for i in range(7):
        v=[-p]*7; v[i]=6*p; vecs.append(v)
    for S in itertools.combinations(range(7),3):
        v=[-3*q]*7
        for s in S: v[s]=4*q
        vecs.append(v)
    return sumzero(vecs)

def config_R6_S6(a,b,c,d,e,f):
    """R^6, standard inner product: 20 vectors with entries a on a triple and -b elsewhere,
    6 permutations of (c,-d,-d,-d,-d,-d), 6 permutations of (e,f,f,f,f,f)"""
    L=[]
    for S in itertools.combinations(range(6),3):
        v=[-b]*6
        for s in S: v[s]=a
        L.append(v)
    for i in range(6):
        v=[-d]*6; v[i]=c; L.append(v)
    for i in range(6):
        v=[f]*6; v[i]=e; L.append(v)
    G=[[int(x==y) for y in range(6)] for x in range(6)]
    return L,G

if __name__=="__main__":
    which=sys.argv[1]
    if which=="R4": L,G=config_R4()
    elif which=="R5": L,G=config_R5(int(sys.argv[2]),int(sys.argv[3]))
    elif which=="R6S7": L,G=config_R6_S7(int(sys.argv[2]),int(sys.argv[3]))
    elif which=="R6S6": L,G=config_R6_S6(*[int(x) for x in sys.argv[2:8]])
    elif which=="file":
        d=json.load(open(sys.argv[2])); L=d["L"]; G=d["G"]
    certify(L,G)
