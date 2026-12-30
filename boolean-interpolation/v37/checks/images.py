"""Numerical consistency checks for entropy through additive maps on two sites."""
from itertools import combinations_with_replacement,product
from math import fsum,log,sqrt
from fractions import Fraction as F
def divergence(p,q):
    return fsum(a*log(a/b) for a,b in zip(p,q) if a)
def entropy(p):
    return -fsum(a*log(a) for a in p if a)
def image(a,b):
    return lambda x: (a if x&1 else 0) ^ (b if x&2 else 0)
def initial():
    for w in combinations_with_replacement(range(16),4):
        joint=[w.count(i)/4 for i in range(16)]
        px=[sum(joint[x::4]) for x in range(4)]
        py=[sum(joint[4*y:4*y+4]) for y in range(4)]
        prod=[px[i%4]*py[i//4] for i in range(16)]
        yield joint,prod
def test():
    count=0
    for v,p in initial():
        h=max(0,divergence(v,p))
        for a,b in product(range(4),repeat=2):
            g=image(a,b)
            f=[(i%4)^g(i//4) for i in range(16)]
            q=[sum(p[i] for i,j in enumerate(f) if y==j) for y in range(4)]
            r=[sum(v[i] for i,j in enumerate(f) if y==j) for y in range(4)]
            assert divergence(r,q)<=h+1e-12
            d=abs(entropy(r)-entropy(q))
            assert d<=2*sqrt(192*h)+h+1e-12
            for t in (-.5,-.125,.125,.5):
                k=log(fsum(x**(1-t) for x in q))
                assert k-t*entropy(q)<=192*t*t+1e-12
            count+=1
    assert count==62016
    print(count,'numerical examples, four tilt values each')
    assert 256==4*64 and 16+F(256,16)==32
    assert 32<67 and F(1,2)>F(1,3)
    for m in range(1,51):
        u=F(1,2)
        for j in range(1,150):
            v=u-u*u/(256*m)
            assert 1/v-1/u>=F(1,256*m)
            assert 1/v>=F(j,256*m)
            u=v.limit_denominator(10**12)
    assert F(1,10)==(F(4,5)-F(1,2))/3==(1-F(4,5))/2
    print('Reciprocal estimates and balancing exponents verified.')
if __name__=='__main__':
    test()
