"""Small tests of the mixed-line projection and chord arguments."""
from itertools import product
from functools import lru_cache
def rank(rows):
    p={}
    for x in rows:
        while x:
            i=x.bit_length()
            if i in p:x^=p[i]
            else:p[i]=x;break
    return len(p)

def test(n):
    N=1<<n
    masks=range(1<<N)
    scalar=[]
    total=checks=0
    for k in range(n+1):
        v=[sum(1<<i for i in range(N) if i&x==i and i.bit_count()<=k)
           for x in range(N)]
        rk=[rank(v[i] for i in range(N) if a>>i&1) for a in masks]
        scalar.append(rk)
        mat=[(0,a,a<<N,a^(a<<N)) for a in v]
        excess={}
        for w in product(range(4),repeat=N):
            S=sum(1<<i for i,l in enumerate(w) if l)
            f=sum(l<<(i*2) for i,l in enumerate(w))
            rows=[m[t] for t,m in zip(w,mat)]
            r=rank(rows)
            extra=r-rk[S]
            assert extra>=0
            for i,l in enumerate(w):
                if l:
                    assert extra>=excess[f-(l<<(2*i))]
                    checks+=1
            # For each pair of sites, check rank gain upper bound
            # when both line tests are upgraded to plane tests.
            for i in range(N):
                if not w[i]:continue
                for j in range(i):
                    if w[j]:
                        ri=mat[i][1 if w[i]!=1 else 2]
                        rj=mat[j][1 if w[j]!=1 else 2]
                        assert rank(rows+[ri,rj])<=r+rk[(1<<i)+(1<<j)]
                        total+=1
            excess[f]=extra
    print(n, "variables", checks, "kernel inclusions", total, "rank checks")
    pos=0
    for i in range(n+1):
        for j in range(i+1,n+1):
            lo,hi=scalar[i],scalar[j]
            for d in masks:
                for z in masks:
                    a,b=z&d,z&~d
                    overlap=lo[d]+lo[~d]-lo[-1]
                    assert lo[b]*hi[-1] >= hi[b]*lo[-1]
                    assert lo[b]*hi[-1]-hi[b]*lo[-1]<=(
                         (lo[z]+overlap)*hi[-1]-hi[z]*lo[-1])
                    pos+=1
    print(pos,"chord checks")
for n in range(1,4):test(n)
