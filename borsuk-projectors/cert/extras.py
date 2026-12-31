#!/usr/bin/env python3
"""Exact side computations quoted in the paper (pure Python integers).
  python3 extras.py orbits     ray orbits of the two cell types of the 16-cover of RP^4
  python3 extras.py nerve      nerves (f-vectors) of the 16-cover and of its restriction to x0^perp
"""
import sys, itertools
from collections import Counter
from certify import config_R5, cell_rays, certify

def vecs_R5(p=3,q=7):
    V=[]
    for i in range(6):
        v=[-p]*6; v[i]=5*p; V.append(v)
    for S in itertools.combinations(range(1,6),2):
        v=[-q]*6; v[0]=q
        for s in S: v[s]=q
        V.append(v)
    return V

def nerve(L,first):
    K=len(L); facets=set()
    for i in range(K):
        for r in cell_rays(L,i):
            vals=[abs(sum(a*b for a,b in zip(l,r))) for l in L]
            m=max(vals); facets.add(tuple(j for j in range(K) if vals[j]==m))
    faces=set()
    for F in facets:
        for k in range(1,len(F)+1): faces.update(itertools.combinations(F,k))
    sizes=Counter(len(F) for F in facets)
    fvec=[sum(1 for F in faces if len(F)==k) for k in range(1,max(sizes)+1)]
    types=Counter(sum(1 for j in F if j<first) for F in facets)
    return dict(sizes),fvec,dict(sorted(types.items()))

if sys.argv[1]=="orbits":
    L,G=config_R5()
    toR6=lambda y: tuple(list(y)+[-sum(y)])
    R=[toR6(r) for r in cell_rays(L,0)]
    print("cell of the simplex vector a_1:",len(R),"rays; (u_1 | sorted other coordinates): multiplicity")
    for k,c in sorted(Counter((r[0],tuple(sorted(r[1:]))) for r in R).items()): print("   ",k,":",c)
    R=[toR6(r) for r in cell_rays(L,6)]
    print("cell of the balanced vector a_S, S={1,2,3}:",len(R),"rays; (sorted on S | sorted on complement): multiplicity")
    for k,c in sorted(Counter((tuple(sorted(r[:3])),tuple(sorted(r[3:]))) for r in R).items()): print("   ",k,":",c)
elif sys.argv[1]=="nerve":
    L,G=config_R5()
    print("16-cover of RP^4: facet sizes, f-vector, facets by number of simplex labels:",nerve(L,6))
    # restriction to the hyperplane orthogonal to x0 = (7,-3,-3,-3,-3,5) inside sum-zero R^6
    V=vecs_R5(); x0=[7,-3,-3,-3,-3,5]
    vals=[abs(sum(a*b for a,b in zip(v,x0))) for v in V]; m=max(vals)
    S0=[j for j in range(16) if vals[j]==m]
    print("labels maximal at x0:",S0,"(indices 0-5 simplex, 6-15 balanced)")
    B=[[0,1,-1,0,0,0],[0,0,1,-1,0,0],[0,0,0,1,-1,0],[16,1,1,1,1,-20]]
    assert all(sum(b)==0 and sum(p*q for p,q in zip(b,x0))==0 for b in B)
    keep=[j for j in range(16) if j not in S0]
    L4=[[sum(p*q for p,q in zip(V[j],b)) for b in B] for j in keep]
    G4=[[sum(p*q for p,q in zip(b,c)) for c in B] for b in B]
    print("restricted configuration: 11 functionals on the 4-dimensional space x0^perp")
    certify(L4,G4,verbose=False)
    print("nerve of the restricted 11-cover of RP^3:",nerve(L4,0))
