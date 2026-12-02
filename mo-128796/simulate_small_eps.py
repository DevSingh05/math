import numpy as np, sys, time
import lin
Lam=lin.Lam; kap=lin.kap
def trig(z): return 1/z+1/(2*z*z)+1/(6*z**3)-1/(30*z**5)+1/(42*z**7)
def make(M):
    idx=np.arange(-M,M+1)
    K=(idx[None,:]-idx[:,None]).astype(float); np.fill_diagonal(K,1.0)
    sg=np.sign(idx[None,:]-idx[:,None]).astype(float)
    KR=(M+1-idx).astype(float); KL=(M+1+idx).astype(float)
    def F(u):
        D=u[None,:]-u[:,None]
        T=-D*(2*K+D)/(K*K*(K+D)**2)
        acc=(sg*T).sum(1)
        acc+=(trig(KR-u)-trig(KR))-(trig(KL+u)-trig(KL))
        return acc
    return idx,F
A=[[],[1/5],[3/40,9/40],[44/45,-56/15,32/9],[19372/6561,-25360/2187,64448/6561,-212/729],
[9017/3168,-355/33,46732/5247,49/176,-5103/18656],[35/384,0,500/1113,125/192,-2187/6784,11/84]]
B5=np.array([35/384,0,500/1113,125/192,-2187/6784,11/84,0])
B4=np.array([5179/57600,0,7571/16695,393/640,-92097/339200,187/2100,1/40])
def run(p,amp=1e-6,rtol=1e-10,gstop=1e-6):
    L=p*np.log(10); ts=(L+0.5*np.log(L))/Lam
    t0=ts+np.log(amp/0.4914)/Lam
    M=int(max(120,8*np.sqrt(2*kap*ts)))
    idx,F=make(M); N=len(idx)
    v,vd=lin.lin(t0,-L,idx)
    y=np.concatenate([v,vd]); rhs=lambda y:np.concatenate([y[N:],F(y[:N])])
    t=t0;h=1e-2;k1=rhs(y);n=0
    while True:
        ks=[k1]
        for s in range(1,7): ks.append(rhs(y+h*sum(a*k for a,k in zip(A[s],ks) if a)))
        Kk=np.array(ks); yn=y+h*(B5@Kk); err=h*((B5-B4)@Kk)
        gn=1+np.diff(yn[:N])
        if gn.min()<=0 or not np.all(np.isfinite(yn)): h*=0.3; continue
        e=np.abs(err).max()/(rtol*np.abs(yn).max())
        if e<=1:
            t+=h;y=yn;k1=ks[6];n+=1
            if gn.min()<gstop: break
        h*=min(3.0,max(0.2,0.9*e**-0.2)) if e>0 else 3.0
    g=1+np.diff(y[:N]); j=int(np.argmin(g)); T=t+g[j]**1.5/3
    return T-ts,(int(idx[j]),int(idx[j+1])),np.sort(g)[1],M,n,L,abs(y[0]),abs(y[N-1])
for p in sys.argv[1:]:
    t=time.time(); r=run(float(p))
    print(f"eps=1e-{p} T-t*={r[0]:.7f} pair={r[1]} 2nd-min-gap={r[2]:.4f} M={r[3]} steps={r[4]} L={r[5]:.1f} edge={r[6]:.1e},{r[7]:.1e} wall={time.time()-t:.0f}s",flush=True)
