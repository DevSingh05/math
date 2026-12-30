# Sanity test 2: for block-triangular MM tensors with unbalanced local ranks (D, D^a, D^b), a^2+b^2<=4/5,
# the asymptotic rank is exactly D (Theorem A of "Euclidean prices for tensors and graphs").
# The chain inequality lower bound must therefore be <= log2 D at every spectral point.
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from scipy.optimize import minimize
from gideal import G, pt
rng=np.random.default_rng(7)
def LB(P,d):
    best=-1
    for t in range(5):
        f=lambda x: -(lambda c: float(np.dot(c,P))+G(c,d))(np.exp(x-x.max())/np.exp(x-x.max()).sum())
        r=minimize(f,rng.normal(size=4),method='Nelder-Mead',options={'xatol':1e-9,'fatol':1e-12,'maxiter':4000})
        best=max(best,-r.fun)
    return best
worst=1e9; ntest=0
while ntest<300:
    sz=[int(2**(rng.random()*10)) for _ in range(6)]
    Ia,Ib,Ja,Jb,Ka,Kb=[max(1,s) for s in sz]
    xr=Ia*Ja+Ia*Jb+Ib*Jb; yr=Ja*Ka+Ja*Kb+Jb*Kb; zr=Ia*Ka+Ia*Kb+Ib*Kb
    r=sorted([xr,yr,zr]); D=r[2]
    a=np.log(r[1])/np.log(D); b=np.log(r[0])/np.log(D)
    if a*a+b*b>0.8: continue
    ntest+=1
    for rep in range(12):
        A=np.pi*rng.random(); B=(np.pi-A)*rng.random(); d=pt(A,B)
        dxy,dxz,dyz=d
        pr=lambda i,j,k: dxz*np.log2(i)+dxy*np.log2(j)+dyz*np.log2(k)
        P=np.array([pr(Ia,Ja,Ka),pr(Ia,Ja,Kb),pr(Ia,Jb,Kb),pr(Ib,Jb,Kb)])
        lb=LB(P,d); gap=np.log2(D)-lb
        worst=min(worst,gap)
        if gap<-1e-7: print('VIOLATION',(Ia,Ib,Ja,Jb,Ka,Kb),d,lb,np.log2(D))
print('tests',ntest,'min log2(D)-LB',worst)
