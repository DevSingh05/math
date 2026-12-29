"""Certified comparison of the two limiting upper expressions, plus finite tests."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import combinations
from math import comb, factorial
from random import Random
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from walk import basis, code, width_precision, need

def comparison():
    p, _ = width_precision()
    out = []
    a = sum(Q(64**j, factorial(j)) for j in range(291))
    b = a+Q(64**291, factorial(291))/(1-Q(64,292))
    for l,r in [(1/b,1/a), (Q('3.0286e-17'),)*2]:
        need(0 < l <= r < Q(31,32), 'active branch')
        # The upper expression is increasing in p and decreasing in eta.
        v = (p[0]*(1-1/(32*(1-r))), p[1]*(1-1/(32*(1-l))))
        out.append(v)
    lo,hi=out[0][0]-out[1][1],out[0][1]-out[1][0]
    need(Q('2.32e-19') < lo < hi < Q('2.34e-19'), 'strict improvement')
    for name,(l,r) in zip(('walk','lists','difference'),[out[0],out[1],(lo,hi)]):
        u,v=int(l*10**38),int(r*10**38)+1
        need(Q(u,10**38)<l<r<Q(v,10**38),'strict bracket')
        print(name,'in (0.%038d, 0.%038d)'%(u,v))

def allsubsets(A):
    x=A
    while True:
        yield x
        if not x:
            break
        x=(x-1)&A

def order_ideal(F,n):
    return all(F >> (x^(1<<i)) & 1 for x in range(1<<n) if F >> x & 1
               for i in range(n) if x >> i & 1)

def finite():
    # A family of subsets of n elements is a bit mask on the 2^n points.
    rng=Random(242)
    counts=[0,0,0]
    for n in range(1,5):
        order=sorted(range(1<<n), key=lambda x:(x.bit_count(),x))
        rows={x:sum(1<<y for y in order if y&x==x) for x in order}
        for _ in range(12):
            tests=[rng.randrange(1,1<<n) for _ in range(rng.randint(1,5))]
            E=sum(1<<x for x in order if any(x&k==0 for k in tests))
            need(order_ideal(E,n),'support')
            for G in allsubsets(E):
                piv={}
                kept=0
                for x in order:
                    u=rows[x]&G
                    while u:
                        top=u.bit_length()-1
                        if top not in piv:
                            piv[top]=u
                            kept|=1<<x
                            break
                        u^=piv[top]
                need(kept.bit_count()==G.bit_count() and kept&E==kept
                     and order_ideal(kept,n),'standard monomials')
                for d in range(n+1):
                    rank=len(basis(row&G for row in code(n,d)))
                    need(rank==sum(1 for x in order if kept>>x&1
                                   and x.bit_count()<=d),'restriction rank')
                counts[0]+=1
            for J in order:
                D=sum(1<<x for x in order if E>>(x|J)&1)
                need(D&E==D and order_ideal(D,n),'union test')
                counts[1]+=1
            for j in range(n+1):
                for i in range(j+1):
                    for K in tests:
                        if j>n-K.bit_count():continue
                        permitted=[x for x in order if x&K==0]
                        small=[x for x in permitted if x.bit_count()==i]
                        large=[x for x in permitted if x.bit_count()==j]
                        for y in small:
                            hits=sum(x&y==y for x in large)
                            need(hits*len(small)==len(large)*comb(j,i),'uniform deletion')
                            counts[2]+=1
    print('Restricted families, union tests, deletion counts',*counts)

if __name__=='__main__':
    comparison()
    finite()
