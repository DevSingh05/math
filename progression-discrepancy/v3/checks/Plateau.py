"""Rational check for matching endpoint distances across a ternary split.

Use Python 3 with assertions enabled. Put CheckFork.py and either CheckInterlaced.py
(default) or CheckSeparate.py (--separate) on PYTHONPATH.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd
import CheckFork as fork
import sys

T,H=fork.T,fork.H
RHO=F(9,5)
KAPPA=F(189,1000)
DELTA=F(422649,2000000)
STEPS=(3,9,27,81)

def parameters():
    # Both endpoints and both corners of the capped distance are cuts.
    planes={(1,0,0,F(0)),(1,0,0,T),(0,1,0,F(0)),(0,1,0,T)}
    edges=[(0,F(0)),(1,F(0)),(0,T)]
    for (i,u),(j,v),d in product(edges,edges,(F(0),DELTA,H-DELTA,H)):
        planes.add((-i,-j,1,u+v-d))
    result=set()
    for rows in combinations(sorted(planes),3):
        a,b,c,z=zip(*rows)
        den=fork.det(a,b,c)
        if den:
            x=fork.det(z,b,c)/den
            y=fork.det(a,z,c)/den
            w=fork.det(a,b,z)/den
            if 0<=x<=T and 0<=y<=T and -H<=w<=2*T:
                result.add((x,y,w))
    return sorted(result)

def points(a,b,c):
    P=(0,a,T)
    Q=(0,b,T)
    S=(c,c+DELTA,c+H-DELTA,c+H)
    pairs=set(product(P,Q))
    pairs.update((u,s-u) for u,s in product(P,S))
    pairs.update((s-v,v) for v,s in product(Q,S))
    return sorted((u-a,v-b) for u,v in pairs if 0<=u<=T and 0<=v<=T and c<=u+v<=c+H)

def verify_distance(old,lam,p,limit):
    assert 0<p<1
    A=F(1,2)+4*lam
    B=16*RHO
    stats=[0,0,0]
    cases={}
    for aa,bb,z in parameters():
        P=points(aa,bb,z)
        h=z-aa-bb
        assert P and all(h<=x+y<=h+H for x,y in P)
        def charge(a,b,x,y):
            distance=min(a+b-h,h+H-a-b,DELTA)
            return old.cost(a,b,x,y,A,B)+KAPPA*B*distance
        def line(a,b):
            return 2*(A*a+B*(a+b)),2*(A*b+B*(a+b))
        def candidates():
            yield from P
            for (u,v),q in combinations(P,2):
                x,y=q[0]-u,q[1]-v
                a,b=line(x,y)
                k=(charge(*q,u,v)-charge(u,v,u,v))/(a*x+b*y)
                yield u+k*x,v+k*y
            for (u,v),q,r in combinations(P,3):
                a,b=line(q[0]-u,q[1]-v)
                d,e=line(r[0]-u,r[1]-v)
                j=a*e-b*d
                if j:
                    c=charge(*q,0,0)-charge(u,v,0,0)
                    f=charge(*r,0,0)-charge(u,v,0,0)
                    yield (c*e-b*f)/j,(a*f-c*d)/j
        # Choose a common centre. No completeness property is needed.
        _,u,v=min((max(charge(*q,x,y) for q in P),x,y) for x,y in candidates())
        slack={}
        for a,b in P:
            s=a+b
            L=limit-charge(a,b,u,v)
            assert L>=0,(aa,bb,z,L)
            slack[s]=min(slack.get(s,L),L)
        def verifies(r):
            assert 0<=2*r<=1
            return all(p*B*(j-i)*(k-j) <=
                       r*(slack[i]+slack[k])+(1-2*r)*slack[j]
                       for i,j,k in product(slack,repeat=3))
        shares=(F(0),F(1,4),F(7,20),F(2,5),F(9,20),F(1,2))
        good=next((r for r in shares if verifies(r)),None)
        assert good is not None,(aa,bb,z,u,v)
        cases[good]=cases.get(good,0)+1
        stats[0]+=1
        stats[1]+=len(P)
        stats[2]+=len(P)**3
    print('Parameters, points, triples',stats)
    print('Shares',cases)
    assert stats==[292,2818,366730]

def ternary(w,penalty):
    b=F(577351,10**6)
    assert 3*b*b>1 and 1-b==2*DELTA and F(1,2)<b<1
    A=w+F(1,3)
    v=((1+w)*b-F(2,3)-penalty*(1-b)/b)/(2*A)
    assert w>=1 and 0<=v<=b and penalty>0
    M=F(2,3)+A*v*v
    assert F(2,3)-F(2,3)*b*(1-b)-penalty*(1-b)+A*(b-v)**2==M
    return F(4,3)*M

def main(separate):
    if not __debug__: raise RuntimeError('Run with assertions enabled')
    if separate:
        import CheckSeparate as old
        fork_bound=F(4386301,10**6)
        root_bound=F(7705316,10**6)
        middle={1:F(280,1000),3:F(33,1000),9:F(37,1000),27:F(38,1000),81:F(0)}
    else:
        import CheckInterlaced as old
        fork_bound=F(4386948,10**6)
        root_bound=F(8196392,10**6)
        middle={1:F(288,1000),3:F(33,1000),9:F(37,1000),27:F(38,1000),81:F(0)}
    root_share=old.W(1)-middle[1]
    assert sum(old.W(t) for t in range(12))==12
    assert all(old.W(t)==old.W(gcd(t,12))>0 for t in range(12))
    fork.W=old.W
    rows=fork.table()
    Y={(r[0],r[1]):y for r,y in rows}
    def combine(t,keys):
        y=sum(Y[t,k] for k in keys)
        return y,sum(Y[t,k]*fork.fork[k][0] for k in keys)/y
    # Leave rows at every even index exactly as in the old table.
    assembled=[(y,co,M) for (t,k,co,M),y in rows if t%2==0]
    y,lam=combine(1,'AE')
    rho=root_share/y
    if separate:
        e=F(136,100000)/root_share
        r=F(2567,100000)/(2*y*lam)
        assert 4*e*old.W(1)+old.W(1)/200 < F(1399,100000)
        assert old.A1/old.W(1)<F(3,4) and 4*r+F(1,200)<1
        for t in (2,6,18,54,162):
            s=t*Y[t,'B']*fork.fork['B'][1]
            rate=F(21 if t==2 else 17,1000)*old.W(t)/s
            assert 0<rate<=1
            old.verify_root('B',rate*old.C)
    else:
        e=old.P1*old.W(1)/root_share
        r=old.P2*old.W(2)/(2*y*lam)
    assert 0<e<1 and 0<r<1
    original=fork.fork['E']
    fork.fork['E']=lam,rho,root_bound
    print('Root y,lambda,rho',y,lam,rho)
    old.verify_sync(e,r)
    fork.fork['E']=original
    assembled.append((y,{1:rho,2:lam,4:F(1)},root_bound))
    specs=set()
    for t in STEPS:
        y,lam=combine(t,'AC' if t==3 else 'AD')
        if separate:
            assert t*y*RHO>=F(89,1000)
            p=old.A3/(t*y*RHO)
        else:
            p=old.C*old.P3*old.W(t)/(t*y*RHO)
            assert p<old.C
        specs.add((lam,p))
        assembled.append((y,{t:RHO,2*t:lam,4*t:F(1)},fork_bound))
        a=t//3
        f=(old.W(t)-middle[t])/t-y*RHO
        assert f>0
        w=9*middle[a]/(a*f)
        penalty=2*y*RHO*KAPPA/f
        assert f*F(4,3)*penalty==y*16*RHO*KAPPA/6
        bound=ternary(w,penalty)
        assembled.append((f,{t:F(1),a:w/9},bound))
        print('Ternary index',a,'f',f,'w',w,'penalty',penalty)
    assert len(specs)==1
    print('Distance row lambda,p',*next(iter(specs)))
    for lam,p in specs: verify_distance(old,lam,p,fork_bound)
    assert all(y>0 and set(co)<=set(fork.nodes) for y,co,M in assembled)
    for t in fork.nodes:
        assert sum(y*co.get(t,0) for y,co,M in assembled)==old.W(t)/t
    L=1-sum(old.W(t)/t for t in fork.nodes)/3
    U=L+sum(y*M for y,co,M in assembled)/3
    assert L>0 and L+sum(y for y,co,M in assembled)/3<=1
    print('Rows',len(assembled),'L',L,'upper',U,float(U))
    assert len(assembled)==30
    assert L==(F(76091,7776000) if separate else F(16187,1728000))
    upper=F(878828 if separate else 881316,10**6)
    assert U+F(1,10**6)<upper
    assert 4*F(16,1000)*F(350,1000) < F(23,1000)
    assert F(16,1000)*2*10**9/132000 > 230 > 130
    assert F(16,1000)/(4*2*10**9)>F(16,10**13)
    cases=[(6848,12563,3000),(6848,12565,30000)] if separate else [
        (6842,12540,3000),(6842,12542,30000)]
    for target,numerator,den in cases:
        B=F(numerator,10000)
        keep=F(den-1,den)
        gap=F(99999,100000)*F(target,1000)*keep/(2*F(987,100))-B*B*upper/4
        assert gap>F(1,1000000) and 8*B*B<13*F(99999,100000)
        print('If graph target',target,'mass',keep,'upper',upper,
              'B',B,'gap',gap,float(gap))

if __name__=='__main__': main('--separate' in sys.argv)
