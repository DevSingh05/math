"""Interval checks for the regional bound and exact tests of the cutoff mixture."""
from fractions import Fraction as F
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from sampling import I, T, normal_tail, require, log2


def numerical():
    R=I(*normal_tail())
    test=lambda x:-x*log2(x)-(1-x)*log2((1-x)/3)-2*(1-R)
    lo,hi=I('.24594969160582'),I('.24594969160586')
    require(test(lo).u<0<test(hi).l,'root')
    p=I(lo.l,hi.u)
    B=log2((1-p)/(3*p))/(I('.0077838')-R)
    require(B.l>F('4.0421'),'cost slope')

    z=log2(4*(1-p)/3)
    h=T(z)
    s=I('.0077838')
    e,b,v=map(I,('.0000085','.0078262','.00345'))
    k=1-z/s
    require(0<R.l and R.u<s.l and 0<e.u<v.l<z.l and z.u<s.l<b.l<h.l and h.u<F(1,2),'rates')
    require(4*e.u<h.l and 0<k.l<=k.u<F(1,8),'range')
    def d(x):
        return x*log2(x/s)+(1-x)*log2((1-x)/(1-s))
    def J(x,y):
        return x-z+y-(T(y)+e)*(h-x)/(h-e)-d(x)-(x-s)*d(e)/(s-e)
    margin=min(J(s,v).l,J(b,v).l,J(b,z+k*b).l,J(h,z+k*h).l)
    require(margin>F('4.6e-8'),'four signs')
    def disjoint(s,q):
        u=-s*log2(1-2*q)
        E=s*log2((1-q)/(1-2*q))-u/3
        return (R+E)/(s-R),u
    a,b=F(1,2**14),F(1,2**13)
    for i in range(75):
        z=(a+b)/2
        if z**3<F(1,2**40):a=z
        else:b=z
    x=I(a,b)
    require(x.l**3<F(1,2**40)<x.u**3,'root of two')
    ep,u=disjoint(I('.075'),x)
    require(ep.u<F('.00046909'),'disjoint')
    ep=I('.00046909')
    bound=(31*p-ep/B)/32

    require(bound.l>F('.2382601371'),'density')
    print('Interior strict margin',float(margin))
    print('B0 > 4.0421 and epsilon < 0.00046909')
    print('Conditional density threshold > 0.2382601371')


def telescope():
    from math import comb
    tests=0
    for m in range(3,15):
        for t in range(1,m-1):
            w=[F(comb(m,r),2**m) for r in range(m+1)]
            wp=[F(comb(m-t,r),2**(m-t)) for r in range(m+1)]
            for j in range(-1,m-t):
                for d in range(j+1,m-t+1):
                    g=[sum(wp[:r+1])-sum(w[:r+1]) for r in range(m+1)]
                    C=g[d]/sum(w[j+1:d+1])
                    last=F(0)
                    for i in range(j+1,d+1):
                        f=C*sum(w[j+1:i+1])/g[i]
                        require(last<=f<=1,'cutoff mixture')
                        require(g[i]*(f-last)+(wp[i]-w[i])*last==C*w[i],'coefficient')
                        last=f
                        tests+=1
                    require(last==1,'probability')
    print(tests,'cutoff identities')
if __name__=='__main__':
    telescope()
    numerical()
