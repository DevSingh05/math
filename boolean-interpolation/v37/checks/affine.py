"""Finite checks for the fixed-line rank argument in Section 11."""
from itertools import product
from math import comb
from random import Random

def checks(m, masks):
    N=2**m
    xs=sorted(range(N), key=int.bit_count)
    cols={x:sum(1<<i for i in range(N) if (i&x)==x) for x in xs}
    n=[sum(comb(m,i) for i in range(t+1)) for t in range(m+1)]+[0]
    count=0
    for mask in masks:
        a,b=mask
        missing=N-(a|b).bit_count()
        pivot={}
        r=[]
        for i,x in enumerate(xs):
            for p in (a,b):
                y=cols[x]&p
                while y:
                    j=y.bit_length()
                    if j not in pivot:
                        pivot[j]=y
                        break
                    y^=pivot[j]
            if i+1==n[x.bit_count()]:
                r.append(len(pivot))
        r.append(0)
        assert r[m]==N-missing
        for t in range(1,m+1):
            assert (r[t]-r[t-1])*comb(m,t-1)<=(r[t-1]-r[t-2])*comb(m,t)
        for d in range(m+1):
            if 2*n[d]>=N:
                break
            assert r[m-d-1]>=N-missing-2*n[d]+r[d]
            for j in range(-1,d):
                assert (r[d]-r[j])*(N-2*n[d]) >= (n[d]-n[j])*(N-2*n[d]-missing)
        count+=1
    print(m,count)

rng=Random(4583)
for m in range(1,4):
    checks(m,product(range(1<<(2**m)),repeat=2))
for m in range(4,10):
    N=2**m
    full=(1<<N)-1
    def examples():
        for i in range(100):
            a,b=rng.getrandbits(N),rng.getrandbits(N)
            yield a,b
            yield a,full^a
            yield full,b
            yield a|(full^b),b
            yield a,0
            yield a,a
            yield a,full^a if i%2==0 else b&a
    checks(m,examples())
