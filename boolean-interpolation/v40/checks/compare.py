"""Rational tests for the signed and scalar comparisons. Python 3.10 or later."""
from fractions import Fraction as Q
from pathlib import Path
import sys
from itertools import product
from math import prod

base=Path(__file__).resolve().parent
sys.path.insert(0, str(base))
from sampling import I,ln,log2,require

def paired(k):
    return [int(''.join(f'{b}{b^t}' for b in bits),2) for t in (0,1) for bits in product((0,1),repeat=k)]

def exact(k,ls):
    M=paired(k)
    scalar=lambda j:prod(1+(-1)**(j>>i&1)*p for i,p in enumerate(ls))
    pair=lambda j:prod(1+p-4*p*(j>>i&1) for i,p in enumerate(ls))
    s=[scalar(j) for j in M]
    f=[sum(pair(i&j) for i in M) for j in M]
    def prob(v):
        return sum(r*(j&1) for r,j in zip(v,M))/sum(v)
    return sum(s)/len(M),sum(f)/len(M)**2,prob(s),prob(f)

def uniform(k,l):
    # P(x_i=1)= (1-l)/2 minus the corresponding normalizer correction.
    a,b,c=1-l*l,1+l*l,1+3*l*l
    B=(b**k+a**k)/2
    F=(c**k+3*a**k)/4
    dB=Q(1,2)*l*(b**(k-1)-a**(k-1))
    dF=Q(3,4)*l*(c**(k-1)-a**(k-1))
    return B,F,(1-l)/2-(1-l*l)*dB/(2*B),(1-l)/2-(1-3*l)*(1+l)*dF/(6*F)

def cutoff(s):
    x=I(*ln(2))*s
    require(0<x.l<=x.u<1,'small exponential')
    v=h=I(1)
    for i in range(1,24):
        h=h*x/i
        v+=h
    l=v+I(0,(h*x/23).u)-1
    gap=log2(1+3*l*l)/2-s*s
    require(0<l.l<l.u<Q(1,3),'lambda')
    return gap

def rank(rows):
    pivots={}
    for x in rows:
        while x:
            j=x.bit_length()
            if j in pivots:
                x^=pivots[j]
            else:
                pivots[j]=x; break
    return len(pivots)

def check_projection():
    count=0
    for m in range(1,6):
        # A = full even-weight code and B a one-dimensional subcode when possible
        for A,B in [([1<<i for i in range(m)], [2**m-1]),
                    ([(1<<i)+1 for i in range(1,m)], [3] if m>1 else [])]:
            rows=[a|(a<<m) for a in A]+[b<<m for b in B]
            for S,T in product(range(1<<m),repeat=2):
                rank1=rank([(S|(T<<m))&j for j in rows])
                lower=rank([(S|T)&j for j in A])+rank([(S&T)&j for j in B])
                upper=(S|T).bit_count()+len(B)
                require(lower<=rank1<=upper,'projection sandwich')
                count+=1
    print('projection tests',count)

def main():
    for k in range(1,6):
        for l in [Q(1,3),Q(1,10),Q(1,200)]:
            require(exact(k,[l]*(2*k))==uniform(k,l),'direct enumeration')
    print('15 direct moment and marginal enumerations passed')
    B,F,p,q=exact(3,[Q(1,3)]*6)
    require(F-B**3==Q(80,19683),'finite third-power obstruction')
    B,F,p,q=exact(3,[Q(0)]+[Q(1,3)]*5)
    require(p-q==Q(8,2583),'cavity reversal')
    for k,n in [(51,20),(409,200)]:
        B,F,p,q=uniform(k,Q(1,n))
        require(p>q,'homogeneous reversal')
        print('length',2*k,'lambda',1/n,'P_scalar(1)-P_pair(1)',float(p-q))
    for s,t in [('.007828','.00000277794'),('.007807','.00000276214')]:
        gap=cutoff(I(s))
        require(gap.l>Q(t),'exponent')
        print('rate',s,'strict signed exponent above',t,'estimate',float(gap.l))
    check_projection()
if __name__=='__main__':
    main()
