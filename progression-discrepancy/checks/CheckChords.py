"""Exact vertex slack and 35-row arithmetic. Keep CheckFork.py in this directory."""
from fractions import Fraction as F
import CheckFork as base

def weight(t):
    return F((399,1474,772,1109,772,1474)[t%6],1000)

def verify():
    if not __debug__:
        raise RuntimeError('Use Python without -O')
    for key in ('A','E'):
        lam,rho,M=base.fork[key]
        A=F(1,2)+4*lam
        B=16*rho
        n=0
        ratios=[]
        for z in base.vertices():
            P=base.points(*z)
            x,y=base.verify_one(P,lam,rho,M)
            lo=min(u+v for u,v in P)
            hi=max(u+v for u,v in P)
            for u,v in P:
                cost=1-abs(u)-abs(v)+(u*u+v*v)/2+A*((u-x)**2+(v-y)**2)+B*(u+v-x-y)**2
                charge=B*(u+v-lo)*(hi-u-v)
                assert 0<=charge and cost+F(3,4)*charge<=M
                if charge:
                    ratios.append((M-cost)/charge)
                n+=1
        print(key,n,'planar vertices, minimum available factor',min(ratios))
    base.W=weight
    rows=base.table()
    for (t,key,_,_),y in rows:
        print(t,key,y)
    L=1-sum(weight(t)/t for t in base.nodes)/3
    C=L+sum(y*r[3] for r,y in rows)/3
    print('Remaining weight',L)
    print('Upper coefficient',C,float(C))
    assert L==F(31687,3888000)
    assert L+sum(y for r,y in rows)/3<=1
    assert C<F(88984,100000)
    B=F(5,4)
    gap=F(6864,1000)*F(2999,3000)*F(99999,100000)/(2*F(987,100))-B*B*F(88985,100000)/4
    assert gap>F(3,1000000)
    assert 8*B*B<13*F(99999,100000)
    print('Margin',gap,float(gap))

if __name__=='__main__':
    verify()
