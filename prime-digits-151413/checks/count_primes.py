"""Counts, for all primes p <= X, how often the last digit d_a = p mod (n + 3m + a) is prime (a = 0, 1, 2),
with n = floor(sqrt p) and m = floor(p^(1/4)/3 + 1/2), and compares with the conjectured C*v_a/4 * X/(log X)^2.
Usage: python count_primes.py 3e8   (needs numpy; a few seconds and about 1 GB of memory)
"""
import numpy as np, math, sys
X=int(float(sys.argv[1]))
s=np.ones(X+1,dtype=bool); s[:2]=False
for i in range(2,int(X**.5)+1):
    if s[i]: s[i*i::i]=False
p=np.nonzero(s)[0].astype(np.int64)
n=np.floor(np.sqrt(p.astype(np.float64))).astype(np.int64)
n[n*n>p]-=1; n[(n+1)*(n+1)<=p]+=1
# m = floor(p^(1/4)/3 + 1/2), computed exactly: m is the largest integer with (3m-1.5)^4 <= p, i.e. (6m-3)^4 <= 16p
m=np.floor(p.astype(np.float64)**0.25/3+0.5).astype(np.int64)
for _ in range(2):
    bad=(m>0)&((6*m-3)**4>16*p); m[bad]-=1
    bad=(6*(m+1)-3)**4<=16*p; m[bad]+=1
C=1.0
for l in np.nonzero(s[:10**6])[0]:
    if l>=5: C*=1+1/(l*(l-1))
for cut in [X//100, X//10, X]:
    k=np.searchsorted(p,cut,side='right'); cnt=[]
    for a in range(3):
        b=n[:k]+3*m[:k]+a; d=p[:k]%b; ok=b>=2
        cnt.append(int((s[d]&ok).sum()))
    tot=sum(cnt); M=[C*v/4*cut/math.log(cut)**2 for v in (15,14,13)]
    print(f"X={cut:.0e} counts={cnt} shares={[round(c/tot,4) for c in cnt]} x42={[round(42*c/tot,3) for c in cnt]} count/predicted={[round(float(c/Mi),3) for c,Mi in zip(cnt,M)]}")
print("C=",round(C,6),"target shares",[round(v/42,4) for v in (15,14,13)])
