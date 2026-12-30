"""Finite shortening and channel tests. The rate check uses sampling.py."""
from fractions import Fraction as F
from itertools import product
from random import Random
from math import log2

def require(cond,msg):
    if not cond: raise ValueError(msg)

def subspaces(n):
    out={frozenset([0])}
    for i in range(1<<n):
        out.update([s|frozenset(x^i for x in s) for s in list(out)])
    return out

def submasks(s):
    x=s
    while x:
        yield x
        x=(x-1)&s
    yield 0

def rank_tests():
    count=0
    codes=0
    for n in range(1,5):
        full=(1<<n)-1
        for M in subspaces(n):
            A=[x for x in range(1<<n) if not any((x&y).bit_count()%2 for y in M)]
            rm=[len({x&b for x in M}).bit_length()-1 for b in range(1<<n)]
            ra=[len({x&b for x in A}).bit_length()-1 for b in range(1<<n)]
            for E in range(full+1):
                S=full^E
                C=[x for x in M if not x&S]
                V=list(submasks(E))
                r={b:len({x&b for x in C}).bit_length()-1 for b in V}
                for b in V:
                    require(r[b]==rm[b|S]-rm[S]==b.bit_count()-ra[E]+ra[E^b],'duality')
                for a in [F('0.0077838'),F('0.5'),F('0.9')]:
                    mean=sum((1-a)**b.bit_count()*a**(E^b).bit_count()*(b.bit_count()-ra[b]) for b in V)
                    gamma=mean+abs(ra[full]-(1-a)*E.bit_count())
                    delta=max(a*b.bit_count()-r[b] for b in V)
                    require(0<=delta<=gamma,'defect')
                    g={b:min(a*E.bit_count(),r[b]+delta*int(bool(b))) for b in V}
                    for b in V:
                        require(a*b.bit_count()<=g[b] and abs(g[b]-r[b])<=gamma,'approximation')
                        for c in V:
                            require(g[b]+g[c]>=g[b&c]+g[b|c] and g[b|c]>=g[b],'submodular')
                            count+=1
                    codes+=1
    print('surrogates',codes,'subset pairs',count)

def ent(P):
    return -sum(p*log2(p) for p in P if p)

def test_channels():
    seed=Random(44219)
    cases=0
    for p in [F(1,5),F('0.24594969160583'),F(1,4)]:
        base=((1-p)/3,)*3+(p,)
        for q in range(100):
            n=seed.randint(1,9)
            channel=[]
            for a in range(4):
                w=[seed.randint(0,19) for _ in range(n)]
                if sum(w)==0:w[0]=1
                channel.append([F(x,sum(w)) for x in w])
            J=[[base[i]*channel[i][k] for i in range(4)] for k in range(n)]
            for law in J:
                mass=sum(law)
                if not mass:continue
                p0,p1,p2,p3=[x/mass for x in law]
                for l,h in [(p0+p1,p2+p3),(p0,p1),(p2,p3)]:
                    if not l+h:continue
                    r=max(l,h)/(l+h)
                    d=2-1/r
                    require(F(0)<=d<=1 and r*d==abs(l-h)/(l+h),'flag')
                    value=ent([r*d,1-r*d])-float(r)*ent([d,1-d])-float(r*d)
                    require(abs(value-ent([r,1-r])+1)<1e-12,'modal identity')
                    cases+=1
    print('binary posteriors',cases)

def rate_test():
    import sys
    from pathlib import Path
    sys.path.insert(0,str(Path(__file__).resolve().parent))
    from sampling import I, normal_tail, log2
    R=I(*normal_tail())
    def sign(p):
        return -p*log2(p)-(1-p)*log2((1-p)/3)-2*(1-R)
    lo,hi=I('.24594969160582'),I('.24594969160586')
    require(sign(lo).u<0<sign(hi).l and hi.u<F(1,4),'root')
    p=I(lo.l,hi.u)
    lam=(1-4*p)/3
    threshold=1-R/(1-lam)
    require(lam.u<(1-R).l and threshold.l>F('.99996815'),'reveal fraction')
    print('Sufficient full-entropy sampling fraction above 0.99996815')

if __name__=='__main__':
    rate_test()
    rank_tests()
    test_channels()
