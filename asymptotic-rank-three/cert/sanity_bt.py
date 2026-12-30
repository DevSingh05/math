# Sanity test of the conjectured chain inequality against the trivial upper bound
# BT(I_a,I_b;J_a,J_b;K_a,K_b) <= M(I,J,K):   LB = max_c sum c_l P_l + G(c;d)  must be <= UB
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from scipy.optimize import minimize
from gideal import G, pt
rng=np.random.default_rng(1)
def LB(P,d):
    best=-1
    for t in range(6):
        f=lambda x: -(lambda c: float(np.dot(c,P))+G(c,d))(np.exp(x-x.max())/np.exp(x-x.max()).sum())
        r=minimize(f,rng.normal(size=4),method='Nelder-Mead',options={'xatol':1e-9,'fatol':1e-12,'maxiter':4000})
        best=max(best,-r.fun)
    return best
worst=1e9
for trial in range(400):
    A=np.pi*rng.random(); B=(np.pi-A)*rng.random(); d=pt(A,B)   # (dxy,dxz,dyz)
    if rng.random()<0.3: d=(.75,.75,.75)
    la,lb,ja,jb,ka,kb=[np.log2(rng.integers(1,2**rng.integers(1,8))) for _ in range(6)]
    dxy,dxz,dyz=d
    pr=lambda li,lj,lk: dxz*li+dxy*lj+dyz*lk
    P=np.array([pr(la,ja,ka),pr(la,ja,kb),pr(la,jb,kb),pr(lb,jb,kb)])
    UB=pr(np.log2(2**la+2**lb),np.log2(2**ja+2**jb),np.log2(2**ka+2**kb))
    lbv=LB(P,d)
    worst=min(worst,UB-lbv)
    if lbv>UB+1e-7: print('VIOLATION',d,(la,lb,ja,jb,ka,kb),lbv,UB)
print('min UB-LB over trials',worst)
