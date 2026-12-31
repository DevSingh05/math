#!/usr/bin/env python3
"""Exact certificate that a weighted nearest-line partition of real projective space
has no cell containing two orthogonal lines.

Pure Python integer arithmetic only (no floating point in any decision).

Setting.  E is a Euclidean space with integer coordinates y in Z^n and Gram matrix G
(<y,y'> = y^T G y').  a_1..a_K are integer linear functionals on E (rows of L).
Cell i  =  { y : l_i(y) >= |l_j(y)| for all j }   (a polyhedral cone; the projective cell is its image).
For every i the script
  1. checks that the 2(K-1) inequality normals l_i - l_j, l_i + l_j span Q^n   (cone is pointed);
  2. enumerates ALL extreme rays: for every (n-1)-subset of normals it computes the integer
     generalized cross product r and keeps +r / -r when it satisfies every inequality;
  3. checks r^T G r' > 0 for every pair of extreme rays.
By Minkowski's theorem a pointed polyhedral cone is the conic hull of its extreme rays, and every
extreme ray lies on n-1 linearly independent facet hyperplanes, so step 2 is complete and step 3
gives <u,v> > 0 for all nonzero u,v in the cone.
"""
import sys, itertools, json
from fractions import Fraction
from math import gcd

def det(M):
    n=len(M)
    if n==1: return M[0][0]
    if n==2: return M[0][0]*M[1][1]-M[0][1]*M[1][0]
    if n==3:
        a,b,c=M
        return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]))
    s=0
    for j in range(n):
        if M[0][j]:
            s+=(-1)**j*M[0][j]*det([row[:j]+row[j+1:] for row in M[1:]])
    return s

def cross(rows,n):
    """integer vector orthogonal (standard dot product) to the n-1 given rows; zero iff rank < n-1"""
    return [(-1)**k*det([r[:k]+r[k+1:] for r in rows]) for k in range(n)]

def rank(rows):
    M=[[Fraction(x) for x in r] for r in rows]; rk=0; n=len(M[0])
    for c in range(n):
        p=next((i for i in range(rk,len(M)) if M[i][c]!=0),None)
        if p is None: continue
        M[rk],M[p]=M[p],M[rk]
        for i in range(len(M)):
            if i!=rk and M[i][c]!=0:
                f=M[i][c]/M[rk][c]; M[i]=[x-f*y for x,y in zip(M[i],M[rk])]
        rk+=1
    return rk

def cell_rays(L,i):
    n=len(L[0]); N=[]
    for j in range(len(L)):
        if j==i: continue
        N.append([a-b for a,b in zip(L[i],L[j])]); N.append([a+b for a,b in zip(L[i],L[j])])
    assert rank(N)==n, "cone not pointed"
    rays=set()
    for T in itertools.combinations(range(len(N)),n-1):
        r=cross([N[t] for t in T],n)
        if not any(r): continue
        g=0
        for x in r: g=gcd(g,x)
        r=[x//g for x in r]
        for sgn in (1,-1):
            v=[sgn*x for x in r]
            if all(sum(a*b for a,b in zip(nv,v))>=0 for nv in N):
                rays.add(tuple(v))
    return sorted(rays)

def certify(L,G,verbose=True):
    n=len(L[0]); K=len(L)
    def ip(u,v): return sum(u[a]*G[a][b]*v[b] for a in range(n) for b in range(n))
    worst=None; total=0
    for i in range(K):
        R=cell_rays(L,i)
        assert R, "empty cell"
        # the generator l_i itself must be strictly inside: every ray has l_i(r) > 0
        assert all(sum(a*b for a,b in zip(L[i],r))>0 for r in R)
        nr=[ip(r,r) for r in R]
        assert all(x>0 for x in nr)
        cmin=None
        for a in range(len(R)):
            for b in range(a+1,len(R)):
                p=ip(R[a],R[b])
                if p<=0:
                    print("FAIL: cell",i,"rays",R[a],R[b],"inner product",p); return None
                c2=Fraction(p*p,nr[a]*nr[b])
                if cmin is None or c2<cmin: cmin=c2
        total+=len(R)
        if verbose: print(f"cell {i:2d}: {len(R):3d} extreme rays, min cos^2 = {cmin} ~ cos {float(cmin)**0.5:.6f}",flush=True)
        if worst is None or cmin<worst: worst=cmin
    print(f"PASS: K={K} cells in dimension n={n}; {total} extreme rays in all; "
          f"min cos^2 over all cells = {worst} (cos ~ {float(worst)**0.5:.6f}); "
          f"max squared Frobenius diameter of a part = 2-2*cos^2 = {2-2*worst} < 2")
    return worst

def config_R4():
    # 11 vectors in Z^4, standard inner product
    L=[[4,4,-4,-4],[4,-4,4,-4],[4,-4,-4,4]]
    for i in range(4):
        v=[1]*4; v[i]=8; L.append(v)
    for i in range(4):
        v=[3]*4; v[i]=-6; L.append(v)
    G=[[int(a==b) for b in range(4)] for a in range(4)]
    return L,G

def config_R5(p=3,q=7):
    # E = {u in R^6 : sum u = 0}; coordinates y in Z^5 via u = sum_j y_j (e_j - e_6)
    # 6 simplex vectors p*(6 e_i - 1), 10 balanced vectors q*(1_S - 1_{S^c}), |S|=3
    vecs=[]
    for i in range(6):
        v=[-p]*6; v[i]=5*p; vecs.append(v)
    for S in itertools.combinations(range(1,6),2):
        v=[-q]*6; v[0]=q
        for s in S: v[s]=q
        vecs.append(v)
    B=[[int(j==c)-int(c==5) for c in range(6)] for j in range(5)]      # basis e_j - e_6
    L=[[sum(v[c]*B[j][c] for c in range(6)) for j in range(5)] for v in vecs]
    G=[[sum(B[a][c]*B[b][c] for c in range(6)) for b in range(5)] for a in range(5)]
    return L,G

if __name__=="__main__":
    which=sys.argv[1]
    if which=="R4": L,G=config_R4()
    elif which=="R5":
        p=int(sys.argv[2]) if len(sys.argv)>2 else 3; q=int(sys.argv[3]) if len(sys.argv)>3 else 7
        L,G=config_R5(p,q)
    elif which=="file":
        d=json.load(open(sys.argv[2])); L=d["L"]; G=d["G"]
    print("functionals:"); [print("  ",r) for r in L]
    certify(L,G)
