# Checks every structural claim used in the proof of the A376842 statement against direct computation.
import sys
from tet import towers, v, compress
S={2,4,5,6,8,9,19,28,46,64,82,2486,2684,3971,4268,4862,6248,6842,7931,8426,8624}
K=10
def exact_T(n,k,cap):
    t=1
    for _ in range(k):
        if t*len(bin(n))>4*len(bin(cap))+64 : return cap
        t=n**t
        if t>cap: return cap
    return t
def check(n):
    global K
    K=10
    while True:
        r=check1(n)
        if r!='MOREK': return r
        K*=2
def check1(n):
    D=60
    while True:
        M=10**D; t=towers(n,K+2,D)
        diffs=[]
        for k in range(0,K+1):
            (x,bx),(y,by)=t[k],t[k+1]
            diffs.append((y-x) if not by else (y-x)%M)
        CAP=D-4
        A=[min(v(2,d),CAP) if d else CAP for d in diffs]; C=[min(v(5,d),CAP) if d else CAP for d in diffs]
        st=[min(x,y) for x,y in zip(A,C)]
        # need true stable digits below cap for k<=K
        if max(st)<CAP: break
        D*=2
    cap=CAP
    # ---- predicted valuations
    if n%5==0:   # Case I
        e=v(5,n); s=v(2,n*n-1)-1; a0=v(2,n-1)
        pa=[a0+k*s for k in range(K+1)]
        pc=[0]+[min(e*exact_T(n,k-1,10**6),cap) for k in range(1,K+1)]
        case='I'
    else:
        tt=next(t for t in (1,2,4) if pow(n,t,5)==1)
        g=v(5,n**tt-1); m=((n**tt-1)//5**g)%5
        if n%2==0:  # Case II
            nu=v(2,n)
            pa=[0]+[min(nu*exact_T(n,k-1,10**6),cap) for k in range(1,K+1)]
            j=-1 if tt==1 else (1 if (tt==2 or n%4==0) else 2)
            case='II'
        else:
            s=v(2,n*n-1)-1; a0=v(2,n-1)
            pa=[a0+k*s for k in range(K+1)]
            j=-1 if tt==1 else (0 if (tt==2 or n%4==1) else 1)
            case='III'
        pc=[g*max(k-j,0) for k in range(K+1)]
    for k in range(K+1):
        assert min(pa[k],cap)==A[k], (n,'a',k,pa,A)
        assert min(pc[k],cap)==C[k], (n,'c',k,pc,C)
    # ---- b from the Lean definition, using actual stable digits (heights 1..K)
    sp=[None,st[1]]+[st[k]-st[k-1] for k in range(2,K+1)]
    assert all(st[k]>=st[k-1] for k in range(2,K+1))
    b=K
    while b>1 and sp[b-1]==sp[K]: b-=1
    if b+3>K-1: return 'MOREK'
    dig=[(10-(diffs[k]//10**st[k])%10)%10 for k in range(K+1)]
    res=compress(*dig[b:b+4])
    assert res in S,(n,res)
    # ---- claims about b and digits
    if case=='I':
        assert all(A[k]<C[k] for k in range(b,K+1)) and all(dig[k]==5 for k in range(b,K+1))
    elif case=='II':
        if j>=1: assert b==j+1
        else: assert b==(3 if nu<2*g else 2)
        assert b>=2 and all(C[k]<A[k] for k in range(b,K+1))
        rho=(m*pow(tt,-1,5)*pow(pow(2,g,5),-1,5))%5
        for k in range(2,K): 
            assert dig[k]%2==0 and dig[k]!=0 and (dig[k+1]-rho*dig[k])%5==0,(n,k,dig,rho)
    else:
        ident = (j==-1 and a0==g and s==g)
        if ident:
            c=g; kp=(n-1)//10**c
            assert (n-1)%10**c==0 and kp%2 and kp%5 and c>=2 and b==2
            for k in range(0,K+1): assert dig[k]==(-pow(kp,k+1,10))%10,(n,k,dig)
        else:
            assert not any(A[k]==C[k] for k in range(b,K+1)),(n,b,A,C)
            if A[K]<C[K]:
                assert all(A[k]<C[k] and dig[k]==5 for k in range(b,K+1))
            else:
                assert all(C[k]<A[k] for k in range(b,K+1))
                rho=(pow(n,n,5)*m*pow(tt,-1,5)*pow(pow(2,g,5),-1,5))%5
                for k in range(1,K):
                    if C[k]<A[k] and C[k+1]<A[k+1]:
                        assert (dig[k+1]-rho*dig[k])%5==0,(n,k,dig,rho)
    return case
if __name__=="__main__":
    lo,hi=int(sys.argv[1]),int(sys.argv[2])
    from collections import Counter
    cnt=Counter()
    for n in range(lo,hi):
        if n%10: cnt[check(n)]+=1
    print("all claims verified for",lo,"<= n <",hi,dict(cnt))
