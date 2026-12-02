import sys, math, itertools, time
from fractions import Fraction as F
import numpy as np

# ---------- (i) exact DP over (seen set, time) vs triangular formula ----------
def dp_exact(p):
    n=len(p); cur={0:F(1)}; w={}
    for t in range(1,2*n+1):
        nxt={}
        for A,pr in cur.items():
            for i in range(n):
                B=A|(1<<i)
                q=pr*p[i]
                if 2*bin(B).count('1')==t: w[B]=w.get(B,0)+q
                else: nxt[B]=nxt.get(B,0)+q
        cur=nxt
    assert not cur
    return w
def tri(p):
    n=len(p); w={}
    sets=sorted(range(1,1<<n),key=lambda s:bin(s).count('1'))
    for A in sets:
        pa=sum(p[i] for i in range(n) if A>>i&1); k=bin(A).count('1')
        v=pa**(2*k)
        B=(A-1)&A
        while B:
            v-=w[B]*pa**(2*(k-bin(B).count('1'))); B=(B-1)&A
        w[A]=v
    return w
def part1():
    vecs=[[F(1,2),F(1,3),F(1,6)],[F(1,10),F(2,10),F(3,10),F(4,10)],[F(1,3)]+[F(2,15)]*5,
          [F(7,20),F(5,20),F(4,20),F(2,20),F(1,20),F(1,20)],[F(1,28)*k for k in range(1,8)]]
    for p in vecs:
        assert sum(p)==1
        a=dp_exact(p); b=tri(p)
        ok=all(a.get(s,0)==b[s] for s in b) and sum(a.values())==1
        EN=sum(bin(s).count('1')*v for s,v in b.items())
        print("vec",[str(x) for x in p],"agree",ok,"EN=",EN,"=%.10f"%float(EN))

# ---------- banded exact DP for heavy + n uniform light ----------
def band(n, heavy, checkpoints=(), eps=1e-22):
    h=len(heavy); b=1-sum(heavy); nf=1<<h
    pc=[bin(f).count('1') for f in range(nf)]
    seenmass=[sum(heavy[i] for i in range(h) if f>>i&1) for f in range(nf)]
    lo=0; P=np.zeros((nf,1)); P[0,0]=1.0
    t=0; ET=0.0; mass=1.0; lost=0.0; surv={}; ptot=0.0
    cps=set(checkpoints)
    while True:
        w=P.shape[1]; L=np.arange(lo,lo+w)
        Q=np.zeros((nf,w+1))
        up=b*(1-L/n); rep=b*L/n
        for f in range(nf):
            Q[f,1:]+=P[f]*up
            Q[f,:w]+=P[f]*(rep+seenmass[f])
            for i in range(h):
                if not f>>i&1: Q[f|(1<<i),:w]+=P[f]*heavy[i]
        t+=1
        if t%2==0:
            for f in range(nf):
                idx=t//2-pc[f]-lo
                if 0<=idx<=w:
                    ET+=t*Q[f,idx]; ptot+=Q[f,idx]; Q[f,idx]=0.0
        col=Q.sum(axis=0); nz=np.nonzero(col>eps)[0]
        if len(nz)==0: break
        a,z=nz[0],nz[-1]+1
        lost+=col[:a].sum()+col[z:].sum()
        P=Q[:,a:z]; lo+=a
        mass=P.sum()
        if t in cps: surv[t]=mass
        if mass<1e-15: break
    return ET/2, surv, ptot, lost, t

def qform(heavy,b):
    h=len(heavy); nf=1<<h
    r=[(1-math.sqrt(max(0,1-4*b*sum(heavy[i] for i in range(h) if f>>i&1))))/(2*b) for f in range(nf)]
    pc=[bin(f).count('1') for f in range(nf)]
    c=[0]*nf
    for S in sorted(range(nf),key=lambda s:-pc[s]):
        c[S]=1-sum(c[U]*r[U]**(2*(pc[U]-pc[S])) for U in range(nf) if U!=S and U&S==S)
    return c,r

def q_chain(heavy,b,Z=4000):
    # independent: P(never return to 0) for fresh-light chain, via exact transient DP in time
    h=len(heavy); nf=1<<h
    seen=[sum(heavy[i] for i in range(h) if f>>i&1) for f in range(nf)]
    P=np.zeros((nf,Z+2)); P[0,0]=1; ruin=0.0
    for t in range(Z):
        Q=np.zeros_like(P)
        for f in range(nf):
            Q[f,1:]+=P[f,:-1]*b
            Q[f,:-1]+=P[f,1:]*seen[f]
            for i in range(h):
                if not f>>i&1: Q[f|(1<<i),1:]+=P[f,:-1]*heavy[i]
        ruin+=Q[:,0].sum(); Q[:,0]=0; P=Q
    return 1-ruin   # P(T_inf > Z)

def q_sim(heavy,b,trials,rng,cap=60):
    h=len(heavy); cum=np.cumsum([b]+list(heavy)); surv=0
    for _ in range(trials):
        z=0; S=0
        while True:
            u=rng.random(); k=int(np.searchsorted(cum,u,side='right'))
            if k==0: z+=1
            else:
                bit=1<<(k-1)
                if S&bit: z-=1
                else: S|=bit; z+=1
            if z==0: break
            if z>=cap: surv+=1; break
    p=surv/trials
    return p, math.sqrt(p*(1-p)/trials)

def sim_real(n,a,trials,rng):
    # one heavy type; vectorised over trials; returns N samples
    bal=np.zeros(trials,dtype=np.int64); L=np.zeros(trials,dtype=np.int64); seen=np.zeros(trials,dtype=bool)
    N=np.zeros(trials); idx=np.arange(trials); t=0
    while len(idx):
        u=rng.random(len(idx)); v=rng.random(len(idx))
        heavy=u<a
        new=np.where(heavy,~seen,v<1-L/n)
        L+= (new&~heavy); seen|=heavy
        bal+=np.where(new,1,-1); t+=1
        dead=bal==0
        if dead.any():
            N[idx[dead]]=t/2; keep=~dead
            idx=idx[keep]; bal=bal[keep]; L=L[keep]; seen=seen[keep]
    return N

def root_tau(b):
    lo,hi=1e-9,2.0
    g=lambda u:1-math.exp(-b*u)-u/2
    for _ in range(200):
        mid=(lo+hi)/2
        if g(mid)>0: lo=mid
        else: hi=mid
    return lo

if __name__=="__main__":
    what=sys.argv[1]; rng=np.random.default_rng(456826)
    t0=time.time()
    if what=="1": part1()
    if what=="2":
        for heavy in ([0.2,0.1],[0.25,0.15],[0.3,0.05],[0.1,0.1,0.1]):
            b=1-sum(heavy); c,r=qform(heavy,b)
            qc=q_chain(heavy,b); qs,se=q_sim(heavy,b,40000,rng)
            print("heavy",heavy,"q formula %.8f  chain(T_inf>4000) %.8f  sim %.5f +- %.5f"%(c[0],qc,qs,se))
            # check f_S boundary and recursion numerically
            nf=len(c); pc=[bin(f).count('1') for f in range(nf)]
            f=lambda S,z: sum(c[U]*(r[U]**(z+2*(pc[U]-pc[S])) if (z+2*(pc[U]-pc[S])>0 or r[U]>0) else 1.0) for U in range(nf) if U&S==S)
            err=0
            for S in range(nf):
                err=max(err,abs(f(S,0)-1))
                aS=sum(heavy[i] for i in range(len(heavy)) if S>>i&1)
                for z in range(1,30):
                    rhs=b*f(S,z+1)+aS*f(S,z-1)+sum(heavy[i]*f(S|(1<<i),z+1) for i in range(len(heavy)) if not S>>i&1)
                    err=max(err,abs(rhs-f(S,z)))
            print("   max recursion/boundary residual %.2e"%err)
        # finite n: P(T > n/10) for two heavy
        heavy=[0.2,0.1]; c,_=qform(heavy,0.7); tau=root_tau(0.7)
        for n in (1000,10000,100000):
            EN,surv,pt,lost,t=band(n,heavy,checkpoints=(n//10,))
            print("  n=%d two heavy: P(T>n/10)=%.6f (q=%.6f)  EN/n=%.6f (q tau/2=%.6f) mass %.12f lost %.1e"%(n,surv[n//10],c[0],EN/n,c[0]*tau/2,pt,lost))
    if what=="3":
        for a in (1/3,0.2,0.45):
            b=1-a; tau=root_tau(b); q=1-(a/b)**2
            for n in (1000,10000,100000):
                EN,surv,pt,lost,t=band(n,[a],checkpoints=(n//10,))
                print("a=%.3f n=%d EN/n=%.6f claim %.6f  P(T>n/10)=%.6f q=%.6f  mass %.12f"%(a,n,EN/n,q*tau/2,surv[n//10],q,pt))
        N=sim_real(20000,1/3,20000,rng); 
        print("sim a=1/3 n=20000: EN/n=%.5f +- %.5f ; frac N>n/20: %.4f"%(N.mean()/20000,N.std()/math.sqrt(len(N))/20000,(N>1000).mean()))
        print("uniform check (a->0): tau/2 for b=1:",root_tau(1.0)/2)
    if what=="4":
        prev=None
        for n in (10**3,10**4,10**5,10**6,10**7):
            EN,surv,pt,lost,t=band(n,[0.5])
            s="" if prev is None else " local exponent %.4f"%(math.log(EN/prev[1])/math.log(n/prev[0]))
            print("crit n=%d EN=%.6f EN/n^(1/3)=%.5f mass %.12f lost %.1e tmax %d%s"%(n,EN,EN/n**(1/3),pt,lost,t,s)); prev=(n,EN)
            sys.stdout.flush()
        for n in (10**3,10**5):
            N=sim_real(n,0.5,400000,rng)
            print("sim crit n=%d EN=%.4f +- %.4f"%(n,N.mean(),N.std()/math.sqrt(len(N))))
        # two heavy critical
        prev=None
        for n in (10**3,10**4,10**5,10**6):
            EN,surv,pt,lost,t=band(n,[0.3,0.2])
            s="" if prev is None else " local exponent %.4f"%(math.log(EN/prev[1])/math.log(n/prev[0]))
            print("crit two-heavy n=%d EN=%.6f%s"%(n,EN,s)); prev=(n,EN)
    if what=="5":
        for a in (0.6,0.75,0.9):
            for n in (100,10**3,10**4,10**5):
                EN,surv,pt,lost,t=band(n,[a])
                print("sub a=%.2f n=%d EN=%.8f claim %.8f"%(a,n,EN,1/(2*a-1)))
            N=sim_real(10**4,a,400000,rng)
            print("   sim n=1e4 EN=%.4f +- %.4f"%(N.mean(),N.std()/math.sqrt(len(N))))
    print("time %.1fs"%(time.time()-t0))
