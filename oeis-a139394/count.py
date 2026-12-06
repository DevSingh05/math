# Independent check (no sieve of the full range): Lucy_Hedgehog-style combinatorial computation of
#   pi(x) and  S(x) = sum_{p<=x} chi(p),  chi = nontrivial character mod 3  (S = pi(x;3,1) - pi(x;3,2)).
# Then pi(x;6,1) = pi(x;3,1) = (pi(x) - 1 + S)/2  (prime 3 excluded),  pi(x;6,5) = pi(x;3,2) - 1.
import numpy as np, sys
from math import isqrt
def lucy(x):
    r=isqrt(x)
    ar=np.arange(0,r+1,dtype=np.int64)
    lo1=ar-1; lo1[0]=0                      # count of m in 2..v
    loc=(ar%3==1).astype(np.int64)-1; loc[0]=0   # sum chi(m), m in 2..v
    big=np.empty(r+1,dtype=np.int64); big[0]=0; big[1:]=x//ar[1:]
    hi1=big-1; hi1[0]=0
    hic=(big%3==1).astype(np.int64)-1; hic[0]=0
    for p in range(2,r+1):
        if lo1[p]==lo1[p-1]: continue
        c1=lo1[p-1]; cc=loc[p-1]; chi=(1 if p%3==1 else (-1 if p%3==2 else 0)); p2=p*p
        m=min(r,x//p2)
        i=np.arange(1,m+1,dtype=np.int64); d=i*p
        k=min(m, r//p)        # for i<=k, d<=r -> use hi[d]
        t1=np.empty(m,dtype=np.int64); tc=np.empty(m,dtype=np.int64)
        t1[:k]=hi1[d[:k]]; tc[:k]=hic[d[:k]]
        if k<m:
            q=x//d[k:]
            t1[k:]=lo1[q]; tc[k:]=loc[q]
        hi1[1:m+1]-= (t1-c1)
        if chi: hic[1:m+1]-= chi*(tc-cc)
        if p2<=r:
            v=np.arange(r,p2-1,-1,dtype=np.int64)
            # must update in decreasing v using old values of smaller indices: v//p < p2 <= v, and v//p < all updated? v//p <= r//p < p2 only if r < p^3; do safe sequential-by-block update
            q=v//p
            # values lo[q] with q>=p2 would already be modified if we went downward; process downward exactly:
            if q.max()<p2:
                lo1[v]-= (lo1[q]-c1)
                if chi: loc[v]-= chi*(loc[q]-cc)
            else:
                for vv in range(r,p2-1,-1):
                    lo1[vv]-= (lo1[vv//p]-c1)
                    if chi: loc[vv]-= chi*(loc[vv//p]-cc)
    return int(hi1[1]), int(hic[1])
for x in [10**9, 10**11] + [int(s) for s in sys.argv[1:]]:
    P,S=lucy(x)
    p31=(P-1+S)//2; p32=P-1-p31
    print('x=%d pi=%d S=pi31-pi32=%d  pi(x;6,1)=%d  pi(x;6,5)=%d'%(x,P,S,p31,p32-1),flush=True)
