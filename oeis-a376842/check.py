# Independent check of the Lean statement oeis-a376842 (written by the referee, shares no code with the proof scripts).
import sys
SET={2,4,5,6,8,9,19,28,46,64,82,2486,2684,3971,4268,4862,6248,6842,7931,8426,8624}
def val(x,p,cap):
    v=0
    while v<cap and x%p==0: x//=p; v+=1
    return v
def run(n,D,K):
    M=10**D
    T=[1]; exact=True; cur=1
    res=[1]
    for k in range(K+2):
        if exact:
            if cur*len(str(n))<4000:   # n**cur small enough to hold exactly
                cur=n**cur; res.append(cur%M)
                if cur>=M*M: exact=False; r=cur%M
            else:
                exact=False; r=pow(n,cur,M); res.append(r)
        else:
            r=pow(n,r+M,M); res.append(r)
    st=[];ph=[]
    for k in range(K+1):
        d=(res[k+1]-res[k])%M
        if d==0: return None
        a=val(d,2,D);c=val(d,5,D);s=min(a,c)
        if s>D-5: return None
        st.append(s); ph.append((10-(d//10**s)%10)%10)
    sp=[None]+[st[1]]+[st[k]-st[k-1] for k in range(2,K+1)]
    if min(sp[2:])<0: return ('NONMONO',)
    b=K
    while b>1 and sp[b-1]==sp[K]: b-=1
    if b>K-5: return None
    s1,s2,s3,s4=ph[b:b+4]
    out = (s1 if s1==s2 else 10*s1+s2) if (s1==s3 and s2==s4) else 1000*s1+100*s2+10*s3+s4
    return b,out
lo,hi=int(sys.argv[1]),int(sys.argv[2]); bad=0; hist={}
for n in range(lo,hi):
    if n%10==0: continue
    D,K=120,12
    r=run(n,D,K)
    while r is None and D<5000: D*=2; K+=4; r=run(n,D,K)
    if r is None or r[0]=='NONMONO' or r[1] not in SET: bad+=1; print('BAD',n,r)
    else: hist[r[1]]=hist.get(r[1],0)+1
    if n in (2,3,4,5,6,7,9,11,15,21,25,101,301,701,901): print(n,r)
print('bad',bad); print(sorted(hist.items()))
