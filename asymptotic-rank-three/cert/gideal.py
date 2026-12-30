import numpy as np
from scipy.optimize import minimize
def H(v):
    v=np.asarray(v,float); v=v[v>1e-300]; return float(-(v*np.log2(v)).sum())
def G(c,d):
    dxy,dxz,dyz=d
    c0,c1,c2,c3=c
    Ht=H(c); Hx=H([c0+c1,c2,c3]); Hy=H([c0,c1,c2+c3]); Hz=H([c0,c1+c2,c3])
    return Hx+Hy+Hz-2*Ht + dyz*(Ht-Hx)+dxz*(Ht-Hy)+dxy*(Ht-Hz)
def maxc(d,tries=20,seed=0):
    rng=np.random.default_rng(seed); best=(-1,None)
    for t in range(tries):
        x0=rng.normal(size=4)
        f=lambda x: -G(np.exp(x-x.max())/np.exp(x-x.max()).sum(),d)
        r=minimize(f,x0,method='Nelder-Mead',options={'xatol':1e-10,'fatol':1e-13,'maxiter':5000})
        if -r.fun>best[0]:
            c=np.exp(r.x-r.x.max()); c/=c.sum(); best=(-r.fun,c)
    return best
def pt(A,B):
    C=np.pi-A-B
    return (np.cos(A/2)**2,np.cos(B/2)**2,np.cos(C/2)**2)
if __name__=='__main__':
    print('sym',maxc((.75,.75,.75)), np.log2(3))
    best=(-1,None,None); viol=0; minratio=(9,None)
    N=60
    for i in range(N+1):
        for j in range(N+1-i):
            A=np.pi*i/N; B=np.pi*j/N
            d=pt(A,B)
            v,c=maxc(d,tries=4)
            ub=min(np.log2(2**d[2]+2**d[1]), np.log2(2+2**d[0]))
            if v>ub+1e-7: viol+=1; print('VIOLATION',d,v,ub,c)
            if v>best[0]: best=(v,d,c)
            s=sum(d)
            if v/s<minratio[0]: minratio=(v/s,d,c)
    print('max over boundary',best); print('violations',viol); print('min ratio G/s',minratio)
