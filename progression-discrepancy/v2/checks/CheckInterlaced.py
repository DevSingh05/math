"""Exact inequalities for interlaced corrections. Put CheckFork.py on PYTHONPATH."""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd
import CheckFork as base

P1,P2,P3=F(2,1000),F(46,1000),F(55,1000)
C=F(7461,10000)
def W(t):
    return F([518,1367,762,1070,915,1367,520,1367,915,1070,762,1367][t%12],1000)
def cost(a,b,x,y,A,B):
    return 1-abs(a)-abs(b)+(a*a+b*b)/2+A*((a-x)**2+(b-y)**2)+B*(a+b-x-y)**2
def slack(s,h):
    return (s-h)*(h+base.H-s)
def verify_root(key,r):
    lam,rho,limit=base.fork[key]
    A,B=F(1,2)+4*lam,16*rho
    def line(a,b):
        return 2*(A*a+B*(a+b)),2*(A*b+B*(a+b))
    checks=0
    for aa,bb,z in base.vertices():
        p=base.points(aa,bb,z)
        h=z-aa-bb
        def charge(a,b,x,y):
            assert slack(a+b,h)>=0
            return cost(a,b,x,y,A,B)+r*C*B*slack(a+b,h)
        def candidate():
            yield from p
            for (u,v),q in combinations(p,2):
                x,y=q[0]-u,q[1]-v
                a,b=line(x,y)
                k=(charge(*q,u,v)-charge(u,v,u,v))/(a*x+b*y)
                yield u+k*x,v+k*y
            for (u,v),q,t in combinations(p,3):
                a,b=line(q[0]-u,q[1]-v)
                d,e=line(t[0]-u,t[1]-v)
                j=a*e-b*d
                if j:
                    c=charge(*q,0,0)-charge(u,v,0,0)
                    f=charge(*t,0,0)-charge(u,v,0,0)
                    yield (c*e-b*f)/j,(a*f-c*d)/j
        assert any(all(charge(a,b,x,y)<=limit for a,b in p) for x,y in candidate())
        checks+=len(p)
    print(key,checks,'vertices with correction fraction',r)
def verify_sync(e,r):
    lam,rho,limit=base.fork['E']
    A,B=F(1,2)+4*lam,16*rho
    n=0
    gap=F(20)
    for aa,bb,z in base.vertices():
        p=base.points(aa,bb,z)
        x,y=base.verify_one(p,lam,rho,limit)
        h=z-aa-bb
        L={}
        for a,b in p:
            assert slack(a+b,h)>=0
            L[a,b]=limit-cost(a,b,x,y,A,B)-C*(1-e)*B*slack(a+b,h)
            assert L[a,b]>=0
        for (a,b),(u,v),(c,d) in product(p,repeat=3):
            pair=(u-a)*(c-u)+(v-b)*(d-v)
            total=(u+v-a-b)*(c+d-u-v)
            diff=(L[a,b]+2*L[u,v]+L[c,d])/4-C*(r*4*lam*pair+e*B*total)
            assert diff>=0,(aa,bb,z,a,b,u,v,c,d,diff)
            gap=min(gap,diff)
            n+=1
    print('E',n,'triples. Minimum slack',gap,'root rate',e,'middle rate',r)
def main():
    if not __debug__:raise RuntimeError('Requires assertions to be enabled')
    base.W=W
    assert sum(W(j) for j in range(12))==12
    assert all(W(t)==W(gcd(t,12)) for t in range(12))
    rows=base.table()
    coeff={(t,k):y for (t,k,_,_),y in rows}
    y=coeff[1,'E']
    e=P1*W(1)/(y*base.fork['E'][1])
    r=P2*W(2)/(2*y*base.fork['E'][0])
    assert 0<e<1 and 0<r<1
    verify_sync(e,r)
    for t,k in [(3,'C'),(9,'D'),(27,'D'),(81,'D')]:
        s=P3*W(t)/(t*coeff[t,k]*base.fork[k][1])
        assert 0<s<1
        verify_root(k,s)
    L=1-sum(W(t)/t for t in base.nodes)/3
    U=L+sum(y*r[3] for r,y in rows)/3
    print('L',L,'U',U)
    assert L+sum(y for r,y in rows)/3<=1
    assert U<F(882968,10**6)
    for B,target in [(F(12528,10000),6842)]:
        gap=F(99999,100000)*F(target,1000)*F(2999,3000)/(2*F(987,100))-B*B*F(88297,100000)/4
        print('B',B,'if graph target',target,'gap',gap,float(gap))
        assert gap>0 and 8*B*B<13*F(99999,100000)
if __name__=='__main__': main()
