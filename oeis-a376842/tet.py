import sys
from collections import Counter
def v(p,x):
    c=0
    while x%p==0: x//=p; c+=1
    return c
def towers(n,K,D):
    """residues of n^^k mod 10^D for k=0..K, with flag whether true value >= 10^D"""
    M=10**D
    vals=[(1,False)]
    for k in range(K):
        r,big=vals[-1]
        if big:
            e=r+M  # e ≡ true exponent mod lambda(10^D) (lambda | 10^D, D>=2), and e>=D
            vals.append((pow(n,e,M),True))
        else:
            # exact exponent r
            # is n^r >= M ?
            if r*len(str(n)) < 3*D and n**r < M: vals.append((n**r,False))
            else: vals.append((pow(n,r,M),True))
    return vals
def analyse(n,K=14,D=60):
    while True:
        M=10**D
        t=towers(n,K+1,D)
        st=[None]; dig=[None]; ok=True
        for k in range(1,K+1):
            (a,ba),(b,bb)=t[k],t[k+1]
            if not bb: diff=b-a
            else: diff=(b-a)%M
            if diff==0: ok=False;break
            s=min(v(2,diff),v(5,diff))
            if s>=D-3: ok=False;break
            st.append(s); dig.append((10-(diff//10**s)%10)%10)
        if ok: break
        D*=2
    sp=[None,st[1]]+[st[k]-st[k-1] for k in range(2,K+1)]
    b=K
    while b>1 and sp[b-1]==sp[K]: b-=1
    return b,sp,dig
def compress(s1,s2,s3,s4):
    if s1==s3 and s2==s4:
        return s1 if s1==s2 else 10*s1+s2
    return 1000*s1+100*s2+10*s3+s4
def a(n,K=14):
    b,sp,dig=analyse(n,K)
    if b+3>K-2: return a(n,2*K)
    return compress(*dig[b:b+4]),b,sp[b]
if __name__=="__main__":
    exp=[8,46,6248,5,4268,2684,6842,2,-1,4,46,6248,8,5,64,4,28,4862,-1,6248,6248,2486,8,5,46,2684,4862,6842,-1,8426,8426,28,28,5,4,2684,28,82,-1,64,4268,46,4268,5,4862,4,2,6842,-1,5,6,8,6248,5,8426,2684,4268,2]
    got=[a(n)[0] if n%10 else -1 for n in range(2,2+len(exp))]
    print(got==exp)
    if got!=exp: print([(n+2,g,e) for n,(g,e) in enumerate(zip(got,exp)) if g!=e])
    S={2,4,5,6,8,9,19,28,46,64,82,2486,2684,3971,4268,4862,6248,6842,7931,8426,8624}
    lo,hi=int(sys.argv[1]),int(sys.argv[2])
    C=Counter(); bad=[]
    for n in range(lo,hi):
        if n%10==0: continue
        r=a(n)
        C[r[0]]+=1
        if r[0] not in S: bad.append((n,r)); print("BAD",n,r,flush=True)
    print(sorted(C.items())); print(len(bad))
