# Adversarial version of sanity_tomar.py: search (block sizes, spectral point on the curved boundary, law c)
# maximising  LB - log2(D)  subject to a^2+b^2 <= 0.8 (where R~ = D exactly by Theorem A of [T]).
# A positive value would contradict the chain inequality.  EVIDENCE only.
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from scipy.optimize import minimize
from gideal import G, pt
rng=np.random.default_rng(11)
def excess(v):
    L=np.clip(v[:6],0,14)      # log2 sizes Ia,Ib,Ja,Jb,Ka,Kb
    A=np.pi/(1+np.exp(-v[6])); B=(np.pi-A)/(1+np.exp(-v[7])); d=pt(A,B); dxy,dxz,dyz=d
    c=np.exp(v[8:12]-v[8:12].max()); c/=c.sum()
    Ia,Ib,Ja,Jb,Ka,Kb=L
    pr=lambda i,j,k: dxz*i+dxy*j+dyz*k
    P=np.array([pr(Ia,Ja,Ka),pr(Ia,Ja,Kb),pr(Ia,Jb,Kb),pr(Ib,Jb,Kb)])
    lb=float(c@P)+G(c,d)
    l2=lambda *t: np.log2(sum(2.0**u for u in t))
    xr=l2(Ia+Ja,Ia+Jb,Ib+Jb); yr=l2(Ja+Ka,Ja+Kb,Jb+Kb); zr=l2(Ia+Ka,Ia+Kb,Ib+Kb)
    r=sorted([xr,yr,zr]); D=r[2]
    a=r[1]/D; b=r[0]/D
    pen=1e3*max(0,a*a+b*b-0.8)
    return lb-D, pen
best=-1e9
for t in range(300):
    v0=np.concatenate([rng.random(6)*10,rng.normal(size=6)])
    r=minimize(lambda v: -(excess(v)[0]-excess(v)[1]),v0,method='Nelder-Mead',options={'maxiter':6000,'xatol':1e-8,'fatol':1e-10})
    e,p=excess(r.x)
    if p==0 and e>best: best=e; bv=r.x
print('largest LB - log2 D found over 300 adversarial runs (feasible points only):',best)
print('at log2 sizes',np.round(np.clip(bv[:6],0,14),3))
