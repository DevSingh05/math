"""Rate and information intervals for the two observations, in bits."""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from sampling import I, T, log2, normal_tail, require


def certify():
    R=I(*normal_tail())
    def sign(p):
        return -p*log2(p)-(1-p)*log2((1-p)/3)-2*(1-R)
    a,b=I('.24594969160582'),I('.24594969160586')
    require(sign(a).u < 0 < sign(b).l and b.u<Q(1,4), 'root')
    p=I(a.l,b.u)
    lam=(1-4*p)/3
    z=log2(1+lam)
    h=T(z)
    s=z-R
    mu=(1+2*p)/3
    info=R-z+h*mu
    require(0 < R.l <= R.u < lam.l <= lam.u < s.l <= s.u < (h*mu).l < 1, 'rates')
    require(Q('.000010633442') < info.l <= info.u < Q('.000010633443'), 'bits')
    require(Q('.3357444') < (info/R).l <= (info/R).u < Q('.3357445'), 'fraction')
    print('R < lambda < z-R < h*mu')
    print('0.000010633442 < information per position < 0.000010633443')
    print('0.3357444 < fraction of the lower dimension < 0.3357445')


if __name__ == '__main__':
    certify()
