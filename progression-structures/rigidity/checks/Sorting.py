"""Finite checks of the entropy sorting and compensation steps."""
from fractions import Fraction as F
from itertools import product
from math import log, exp
from collections import defaultdict

def entropy(masses):
    return -sum(float(p)*log(float(p)) for p in masses if p)

def information(dist, shifts):
    mixture = defaultdict(F)
    for j in shifts:
        for (z,k),p in dist.items():
            mixture[(z-j,k)] += p/len(shifts)
    return entropy(mixture.values())-entropy(dist.values())

def sort_test():
    count=0
    for m in product(range(4),repeat=5):
        if not sum(m):
            continue
        law={(z,0):F(p,sum(m)) for z,p in enumerate(m) if p}
        for shifts in [(-1,1),(-2,0,0,2),(-3,-1,-1,-1,1,1,1,3)]:
            J=len(shifts)
            rank=[F() for _ in shifts]
            lifted={}
            for z in sorted({x-a for x,_ in law for a in shifts}):
                masses=[law.get((z+a,0),F()) for a in shifts]
                for j,p in enumerate(sorted(masses,reverse=True)):
                    if p:
                        rank[j]+=p/J
                        lifted[(z,j)]=p/J
            assert sum(rank)==1
            assert sum(z*p for (z,_),p in law.items())==sum(z*p for (z,_),p in lifted.items())
            assert log(J)-entropy(rank)<=information(law,shifts)+1e-12
            for test in [(-1,1),(-4,0,0,4),(-2,0,1,1)]:
                assert information(lifted,test)<=information(law,test)+1e-12
                count+=1
    print(count,"sorting comparisons passed.")

def compensation():
    count=0
    for m in range(2,12):
        moment,prob=0,F()
        for signs in product((-1,1),repeat=m):
            weight,cost,x=F(1),F(),F()
            for i,sign in enumerate(signs):
                q=max(F(-1,4),min(F(1,4), ((i+1)*x)/13))
                weight*=1-sign*q
                cost+=q*q
                x=sign+q
            prob+=weight/2**m
            moment+=float(weight**2)*exp(-float(cost))/2**m
            count+=1
        assert prob==1
        assert moment<=1+1e-12
    print(count,"biased sign strings checked.")

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Enable assertions.")
    sort_test()
    compensation()
