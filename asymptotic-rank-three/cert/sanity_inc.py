# Independent consistency test: the upper bounds E_{k,h,l}(p,q,r)^(1/k) of the incidence-algebra paper [INC]
# (valid at every spectral point) must dominate the chain lower bound 2^{max_c G(c)} at every admissible price vector.
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from math import comb
from potentials import CHAIN, maxc, pt
def f(h,j): return 2**j if h==-1 else sum(comb(j,i) for i in range(h+1,j+1))
def E(k,h,l,p,q,r):
    tot=0.0
    for d in range(k+1):
        b=comb(k,d)*sum(comb(k-d,s) for s in range(k-d+1) if (s<=h or k-d-s<=l))
        tot+=b*2.0**(r*d)
    for j in range(k+1):
        a,b2=f(h,j),f(l,k-j)
        if a*b2>0: tot+=comb(k,j)*a**p*b2**q
    return tot
tabs=[(k,h,l) for k in range(1,11) for h in range(-1,k+1) for l in range(-1,k+1)]
worst=(9,None); N=30
pts=[pt(np.pi*i/N,np.pi*j/N) for i in range(N+1) for j in range(N+1-i)]
# also the flat part s=2 of the hull and interior points
for i in range(N+1):
    for j in range(N+1-i):
        th=np.array([i,j,N-i-j])/N; pts.append((1-th[2],1-th[1],1-th[0]))
for d in pts:
    dxy,dxz,dyz=d           # r = xy wire, p = xz wire, q = yz wire in [INC]'s notation
    lb=maxc(CHAIN,d,tries=3)[0]
    ub=min(np.log2(E(k,h,l,dxz,dyz,dxy))/k for (k,h,l) in tabs)
    if ub-lb<worst[0]: worst=(ub-lb,d,lb,ub)
print('points tested',len(pts),' min over points of [log2 upper(INC) - log2 lower(chain)] =',worst)
