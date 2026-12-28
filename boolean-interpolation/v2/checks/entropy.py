"""Checks for the one-bit argument and numerical corollaries. Run with assertions."""
from math import comb, prod, factorial
from random import Random
from fractions import Fraction as F
from collections import Counter
from itertools import product
from statistics import NormalDist

def score(samples):
    # 2 raised to (sample size times entropy in bits)
    n=len(samples)
    return F(n**n,prod(v**v for v in Counter(samples).values()))

def events(wt):
    return [sum(x for j,x in enumerate(wt) if i>>j&1) for i in range(1<<len(wt))]

def check_random(weights,d,alphabet,rng):
    n=weights.count(1)
    assert weights[:n]==(1,)*n
    deg=events(weights)
    M=len(deg)
    a=[i for i,x in enumerate(deg) if x<=d]
    u=[i for i in a if deg[i]==d]
    p=[]
    # Repeated samples, correlated tops and dependent completions are allowed.
    for i in range(7):
        x=[0]*M
        for j in a:x[j]=rng.randrange(alphabet)
        if len(u)>=2 and i%2:x[u[-1]]=x[u[0]]
        if d:x[0]=x[u[0]]
        p.extend([x]*(i%3+1))
    def prefix(ps,i,bit=0):
        return score([tuple(s[j] for j in a if j&bit==0 and deg[j]>=d-i) for s in ps])
    c=[prefix(p,i) for i in range(d+1)]
    comparisons=0
    for i in range(d+1):
        left=F(1)
        for j in range(n):
            for v in range(2):
                b=1<<j
                sliced=[[0 if m&b else s[m]^(v*s[m|b]) for m in range(M)] for s in p]
                left*=prefix(sliced,i,b)
        prev=c[i-1] if i else F(1)
        assert left>=prev**n*(c[i]/prev)**max(0,n-d+i)*c[0]**max(0,n-d)
        comparisons+=1
    def value(x,point):
        y=0
        for j in a:
            if j&point==j:y^=x[j]
        return y
    atoms=[score([value(x,z) for x in p]) for z in range(M)]
    b=comb(n,d)
    tail=sum(comb(n,k) for k in range(d,n+1))
    assert prod(atoms)**b>=c[0]**tail
    return comparisons


def equalities(n,d):
    basis=[x for x in range(1<<n) if x.bit_count()==d]
    values=[sum(1<<j for j,x in enumerate(basis) if x&z==x) for z in range(1<<n)]
    words=range(1<<len(basis))
    a=[score([(x&v).bit_count()%2 for x in words]) for v in values]
    assert prod(a)==(1<<len(words))**sum(comb(n,k) for k in range(d,n+1))


def comparison():
    # For p=a/b, b*h4(p) = log2(b^b 3^(b-a)/(a^a (b-a)^(b-a))).
    for a,b,u,v in [(4,25,1966,1000),(1,512,1603,1000)]:
        assert (b**b*3**(b-a))**v < 2**(b*u)*(a**a*(b-a)**(b-a))**v
    assert F(1966,1000)<2*F(63,64)*F(999,1000)
    assert F(1603,1000)<2*F(43,50)*F(933,1000)
    assert 2**8*4>1000
    # Phi(1.5) by the integral of the exponential series. Pi < 355/113.
    x=F(3,2)
    y=sum((-1)**j*x**(2*j+1)/(2**j*factorial(j)*(2*j+1)) for j in range(14))
    assert y>0 and y*y>F(433,1000)**2*2*F(355,113)
    y=sum((-F(9,8))**j/factorial(j) for j in range(16))
    assert y>0 and (F(7,50)*y)**2*2>F(355,113)/28**2
    # Exact rational bracket for H_2^{-1}(1/2).
    for a,b,below in ((11002,100000,True),(11003,100000,False)):
        assert ((b**b)**2 < 2**b*(a**a*(b-a)**(b-a))**2)==below
    print('Strict comparisons passed, including 4/25, 1/512, 1/28 and the 0.11002 to 0.11003 bracket.')


def numerical():
    from math import log2
    z=NormalDist()
    def h(p):
        return (0 if p==0 else -p*log2(p))-(1-p)*log2((1-p)/3)
    print('Numerical illustrations only')
    for p in (0,1/1024):
        print('critical displacement for',p,round(z.inv_cdf(h(p)/2)/2,10))
    for C in (.5,.75,1,2):
        lo,hi=0.,.25
        for _ in range(64):
            m=(lo+hi)/2
            if h(m)<2*z.cdf(2*C):lo=m
            else:hi=m
        print('displacement',C,'limiting supremum',round((lo+hi)/2,10))


if __name__=='__main__':
    rng=Random(271828)
    trials=prefixes=exact=0
    for w in [(1,)*3,(1,)*4,(1,)*5,(1,)*6,(1,1,1,2),(1,1,1,1,2,3),(1,1,2,2)]:
        for d in range(w.count(1)+1):
            for alph in [2,4,8]:
                for repeat in range(3):
                    prefixes+=check_random(w,d,alph,rng)
                    trials+=1
            if len(w)==w.count(1)<=5:
                equalities(len(w),d)
                exact+=1
    print('Empirical laws',trials,'prefix tests',prefixes,'equality instances',exact)
    comparison()
    numerical()

