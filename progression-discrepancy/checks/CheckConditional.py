"""Exact checks for the moving conditional intervals. Keep CheckFork.py in this directory."""
from fractions import Fraction as F
import CheckFork as base

def weight(t):
    return F((2020,7378,3872,5480,3872,7378)[t%6],5000)

def verify():
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    for r in range(6):
        assert 5000*weight(r)==1000*base.W(r)+4*(399,1474,772,1109,772,1474)[r]
    base.W=weight
    rows=base.table()
    mods={}
    for key,M in [('A',1339945),('E',4316566)]:
        lam,rho,_=base.fork[key]
        for v in base.vertices():
            base.verify_one(base.points(*v),lam,rho/5,F(M,10**6))
        mods[key]=F(M,10**6)+4*rho/5
    w=F(63,40)
    mods['F']=F(8,9)+((1+w)*F(577351,1000000)-F(2,3))**2/(3*w+1)+F(7,10)
    L=1-sum(weight(t)/t for t in base.nodes)/3
    C=L+sum(y*(mods[k] if t==1 else M) for (t,k,_,M),y in rows)/3
    print('Remaining weight',L)
    print('Upper coefficient',C,float(C))
    assert L==F(9913,1215000)
    assert L+sum(y for r,y in rows)/3<=1
    assert C<F(896,1000)
    gap=F(68052,10000)/(2*F(987,100))-F(124,100)**2*F(896,1000)/4
    print('Margin',gap,float(gap))
    assert gap>F(31,100000)

if __name__=='__main__':
    verify()
