"""Exact local certificate for Section 14. Run in a checkout, with assertions."""
from fractions import Fraction as F
from pathlib import Path
from math import gcd
import sys

if not __debug__:
    raise RuntimeError('Run with assertions enabled')
base = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(base/'checks'), str(base/'v3/checks')]
import CheckFork as fork
import CheckSeparate as old
import Plateau as plateau

y, z = F('.18013'), F('.1119045375')
p, r = F('.02095'), F('.010645425')
m0, m1, m2 = F('.2848'), F('.0335'), F('.038')
V = [F('8.00955825'), F('4.386301'), F('1.34471479'), F('1.24134326')]
def m(t):
    return m0 if t % 3 else m1 if t % 9 else m2

# Each tuple gives the three variance weights a,b,c in units of 1/t.
def row(t):
    a, h = (y,p) if t % 3 else (z,r)
    if t % 2:
        b = (old.W(2*t)-h)/2
        c = old.W(1)-m0 if t % 3 else a*plateau.RHO
    else:
        b = old.W(4*t)/2-2*a-h/2
        c = h
    assert min(a,b,c)>0
    return a,b,c

for t,M in zip([1,3,2,6],V):
    a,b,c = row(t)
    lam,rho = b/a,c/a
    print('t',t,'a b c',a,b,c,'lambda rho',lam,rho,'M',M)
    if t==1:
        e,v = F('.00136')/c, F('.02567')/(2*b)
        assert old.A1/old.W(t)<F(3,4)
        assert 4*e*old.W(t)+old.W(t)/200<F('.01399')
        assert 4*v+F(1,200)<1
        fork.fork['E'] = lam,rho,M
        old.verify_sync(e,v)
    elif t==3:
        assert rho==plateau.RHO and c>=F('.089')
        assert lam==F(22334183,8952363) and old.A3/c==F(2108000,8952363)
        plateau.verify_distance(old,lam,old.A3/c,M)
    else:
        rate = old.W(t)*F('.021' if t==2 else '.017')/c
        assert 0<rate<=1
        fork.fork['J'] = lam,rho,M
        old.verify_root('J',rate*old.C)

def bridge(t):
    assert t%2 and t%3==0
    f = old.W(t)-row(t)[2]-m(t)
    assert f>0
    w = 27*m(t//3)/f
    delta = 2*row(t)[2]*plateau.KAPPA/f
    assert f*w/27==m(t//3)
    assert f*F(4,3)*delta==row(t)[2]*16*plateau.KAPPA/6
    return f,plateau.ternary(w,delta)

# At an odd multiple t of three the bridge links t/3 to t.
alloc = (y*(V[0]+V[2])/3+z*(V[1]+V[3])/6)
mass = 2*y/3+2*z/6
for t,n in [(3,9),(9,27),(27,54)]:
    f,M = bridge(t)
    alloc += f*M/n
    mass += f/n
    print('bridge',t,'f',f,'w',27*m(t//3)/f,'M',M)
assert mass<1 and F('.8768267')<alloc<F('.876826705')
print('row mass',mass,'upper',alloc,float(alloc))

# Reconstruct all products separately, including the secondary lag.
import InspectAllocation as record
from collections import Counter
def ledger(t):
    a,b,c = row(t)
    q = Counter({(0,0,0):c})
    def product(poly,w):
        for (i,j),coef in poly.items():
            q[1,i,j] += coef*w
    if t%2==0:
        q[0,0,0] += 2*row(t//2)[1]
        if t%4==0:
            q[0,0,0] += 4*row(t//4)[0]
        else:
            product(record.c,old.W(t)*F('.021' if t%3 else '.017'))
            if t%3:
                q[1,9,9] += 2*row(t//2)[1]*v
    else:
        q[0,0,0] += m(t)
        if t%3:
            product(record.c1,(c+m(t))/old.W(1))
            q[2,9,9] += c*e
        else:
            q[0,0,0] += bridge(t)[0]
            product(record.c3,c/row(3)[2])
    return dict(q)

# All conditions at the receiving index depend only on its residue mod 108.
for t in range(1,109):
    assert ledger(t)==record.spectral(t)
    assert row(t)==row(t+108)
    assert old.W(t)==old.W(gcd(t,12))
print('108 complete local identities, including both lags.')
