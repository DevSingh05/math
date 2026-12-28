"""Exact checks of the rational frequency count and periodic example."""
from itertools import combinations_with_replacement
from collections import Counter
from math import lcm,prod

def test(ds,w):
    D=lcm(*ds)
    cnt=Counter({0:1})
    for d in ds:
        new=Counter()
        for j in range(1,d):
            if min(j,d-j)*w<=d:
                for x,c in cnt.items():
                    new[(x+j*(D//d))%D]+=c
        cnt=new
    assert (cnt[0]*D)**2*w**len(ds) <= prod(ds)**2*2**len(ds)

def main():
    assert __debug__
    c=0
    for r in (2,4,6):
        for ds in combinations_with_replacement(range(1,11),r):
            for w in range(2,11):
                test(ds,w)
                c+=1
    print('Frequency tuples checked',c)
    c=0
    for k in range(4,11):
        p=2**k
        h=lambda n: min(n%(2*p),(-n)%(2*p))
        for j in range(1,p//16+1,2):
            for u in range(p//16+1):
                assert [h(u+z) for z in (0,p,j,p+j)]==[u,p-u,u+j,p-u-j]
                c+=1
    print('Four-cut examples checked',c)
if __name__=='__main__':main()
