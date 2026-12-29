"""Finite checks of the slice argument and the tiny-codimension estimate."""
from math import comb
from fractions import Fraction
from random import Random
from collections import Counter
from statistics import NormalDist
from math import log2

def xor_sum(v, rows):
    x=0
    while v:
        b=v&-v
        x ^= rows[b.bit_length()-1]
        v^=b
    return x

def dependent(rows, forbidden):
    pivots={}
    for i,row in enumerate(rows):
        u=row&forbidden
        bits=1<<i
        while u:
            j=u.bit_length()-1
            if j not in pivots:
                pivots[j]=(u,bits)
                break
            v,x=pivots[j]
            u^=v
            bits^=x
        if not u:
            return bits
    raise AssertionError("no dependence")

def run(weights,d,rng):
    w=len(weights)
    n=weights.count(1)
    D=sum(weights)
    cube=range(1<<w)
    pts=(1<<(1<<w))-1
    degree=[sum(a for i,a in enumerate(weights) if v>>i&1) for v in cube]
    top=[i for i in cube if degree[i]==d]
    B=len(top)
    if B<2:
        return 0
    evals=[sum(1<<x for x in cube if x&i==i) for i in top]
    translated=[sum(1<<x for x in cube if not x&i) for i in top]
    tests=0
    for t in range(1,n+1):
        cnt=Counter(v&((1<<t)-1) for v in top)
        b=min(cnt.get(i,0) for i in range(1<<t))
        if b==0:
            continue
        for k in sorted({0,1,B//2,B-2}):
            if B-k<2:
                continue
            rows=[1<<j for j in range(B)]
            for _ in range(5*B):
                i,j=rng.sample(range(B),2)
                rows[i]^=rows[j]
            rng.shuffle(rows)
            rows=rows[:B-k]
            split=rng.randint(1,len(rows)-1)
            L=min(1<<t,k//b+1)
            cut=(1<<t)-L
            badrows=sum(1<<i for i,v in enumerate(top) if (v&((1<<t)-1))<cut)
            off=sum(1<<x for x in cube if (x&((1<<t)-1))<cut)
            for forbidden,select in ((badrows,True),((1<<B)-(1<<(k+1)),False)):
                z=dependent(rows,forbidden)
                x=xor_sum(z&((1<<split)-1),rows)
                y=xor_sum(z>>split,rows[split:])
                total=x^y
                assert total and not(total&forbidden)
                s=xor_sum(total,evals)
                if x and y:
                    f=xor_sum(x,translated)
                    h=pts^f^s
                elif x:
                    f=s
                    h=xor_sum(rows[split],translated)
                else:
                    f=xor_sum(rows[0],translated)
                    h=s
                both=f&h
                assert not both & ~s
                if select:
                    assert not s & off
                    assert (pts^off).bit_count()==L*(1<<(w-t))
                else:
                    assert total.bit_count()<=k+1
                    assert all(degree[v]<=D-d for v in cube if both>>v&1)
                    assert both.bit_count() <= (k+1)*sum(comb(D-d,j) for j in range(D-2*d+1))
                tests+=1
    return tests

if __name__=='__main__':
    rng=Random(642690)
    cases=[(1,)*i for i in range(2,9)]+[(1,1,1,2),(1,1,1,1,2),(1,1,1,1,2,3),(1,1,1,1,1,2,2)]
    count=sum(run(weights,d,rng) for weights in cases for d in range(1,sum(weights)+1))
    print('Slice and finite intersection checks', count)
    def solve(t):
        a,b=0.0,.25
        for _ in range(60):
            p=(a+b)/2
            if -p*log2(p)-(1-p)*log2((1-p)/3)<t:
                a=p
            else:
                b=p
        return (a+b)/2
    cap=2*NormalDist().cdf(4)
    print('Illustrative estimates at C = 2, alpha = beta = 1/64')
    print('Theorem 1 sufficient threshold',round(solve(cap*63/64),9))
    print('Theorem 1 universal ceiling',round(solve(cap),9))
    print('Theorem 7 width-dependent ceiling',round(solve(cap)*31/32,9))
    assert Fraction(31,32)<1
