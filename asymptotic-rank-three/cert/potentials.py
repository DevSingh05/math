"""Potentials G(c;p) = sum_i H_i - 2H + sum_i p_i (H - H_i) for letter structures; numeric exploration (EVIDENCE only)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from scipy.optimize import minimize
CHAIN=dict(letters=4, x=[[0,1],[2],[3]], y=[[0],[1],[2,3]], z=[[0],[1,2],[3]])
STAR =dict(letters=4, x=[[0,3],[1],[2]], y=[[1,3],[0],[2]], z=[[2,3],[0],[1]])   # letters a,b,c,e = 0,1,2,3
def H(v):
    v=np.asarray(v,float); v=v[v>1e-300]; return float(-(v*np.log2(v)).sum())
def G(st,c,d):
    """d=(d_xy,d_xz,d_yz)"""
    c=np.asarray(c); Ht=H(c)
    Hx=H([c[b].sum() for b in st['x']]); Hy=H([c[b].sum() for b in st['y']]); Hz=H([c[b].sum() for b in st['z']])
    dxy,dxz,dyz=d
    return Hx+Hy+Hz-2*Ht+dyz*(Ht-Hx)+dxz*(Ht-Hy)+dxy*(Ht-Hz)
def maxc(st,d,P=None,tries=6,seed=0):
    rng=np.random.default_rng(seed); best=(-9,None); m=st['letters']
    P=np.zeros(m) if P is None else P
    for t in range(tries):
        def f(x):
            c=np.exp(x-x.max()); c/=c.sum(); return -(G(st,c,d)+float(c@P))
        r=minimize(f,rng.normal(size=m),method='Nelder-Mead',options={'xatol':1e-11,'fatol':1e-14,'maxiter':8000})
        if -r.fun>best[0]:
            c=np.exp(r.x-r.x.max()); best=(-r.fun,c/c.sum())
    return best
def pt(A,B):
    C=np.pi-A-B; return (np.cos(A/2)**2,np.cos(B/2)**2,np.cos(C/2)**2)
if __name__=='__main__':
    for name,st,ub in (('chain',CHAIN,lambda d: min(np.log2(2**d[2]+2**d[1]),np.log2(2+2**d[0]))),
                       ('star',STAR,lambda d: np.log2(2+2**min(d)))):
        v,c=maxc(st,(.75,.75,.75),tries=20)
        print(name,'symmetric point: log2 >=',v,' value',2**v,' c=',c)
        best=(-1,);worst=(9,);viol=0;N=48
        for i in range(N+1):
            for j in range(N+1-i):
                d=pt(np.pi*i/N,np.pi*j/N); v,c=maxc(st,d,tries=3)
                if v>ub(d)+1e-7: viol+=1
                if v>best[0]: best=(v,d,c)
                if v/sum(d)<worst[0]: worst=(v/sum(d),d,c)
        # base triangle s=2
        for i in range(N+1):
            for j in range(N+1-i):
                th=np.array([i,j,N-i-j])/N; d=(1-th[2],1-th[1],1-th[0])
                v,c=maxc(st,d,tries=3)
                if v>ub(d)+1e-7: viol+=1
                if v/2<worst[0]: worst=(v/2,d,c)
        print(name,'max over curved boundary',best[0],2**best[0],best[1]); print(name,'upper-bound violations',viol); print(name,'min ratio',worst)
