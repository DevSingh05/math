"""A rational certificate for the five endpoint obstruction.
Run python3 -IB checks/endpoints.py from the source folder.
"""
import sys
from fractions import Fraction as Q
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from sampling import I, T, ln, log2, require, normal_tail

def d(s,y):
    return (y*log2(y) if y.l>0 else I(0))+(1-s*y)*log2((1-s*y)/(1-s))/s

def row(left,right,c):
    s,S,C=map(I,(left,right,c))
    M=T(s)/s-1-C
    X=d(s,1+M)-T(S)/S-I('1.009')*(T(S)/S-2)
    test=X+M*d(s,C)/(1-C)
    require(M.l>1 and X.l>-2,'sign and monotonicity')
    require(test.l>Q('.00005'),'endpoint contradiction')
    print(left,right,c,format(float(test.l),'.12f'))

def verify():
    require((T(I('.0075'))/I('.0075')-2*I('.0011')).l>2,'H minus E')
    small,large=map(I,('.00102','.0011'))
    require(d(I('.00825'),I(0)).u<Q('1.46') and d(I('.0075'),I('.07')).l>Q('1.07'),'secants')
    require((I(1)/(1-large)).u<Q('1.002'),'exterior test')
    require((1+I('6.5')*large).u<(I('1.009')*(1-large)).l,'interior test')
    row('.0075','.00775','.00102')
    cuts='.00775 .0078 .0079 .00812 .00825'.split()
    for a,b in zip(cuts,cuts[1:]):
        row(a,b,'.0011')
    R=I(*normal_tail())
    target=I('.2382295')
    lower=I('.2382321')
    whole=I('.23823231')
    D=lambda x:T(T(x))
    F=lambda x,z:31*x-63*R-32*z*D(x)
    require(F(I('.0075'),target).u<0 and F(I('.0082'),target).u<0 and F(I('.00783'),target).l>0,'outside rates')
    require(F(I('.00775'),lower).u<0 and F(I('.00783'),lower).l>0,'smaller rates')
    require((D(I('.0082'))/I('.0082')).u<Q('4.04'),'ratio')
    require((I('.00825')-I('.0082')-large*I('.0082')/3).l>0,'large rate')
    p=32*whole/31
    h=-p*log2(p)-(1-p)*log2((1-p)/3)
    require((31*(2-h)-63*R).u<0,'symmetric threshold')
    for u,c in [(whole,large),(lower,small)]:
        cap=u-c/(96*I('4.04'))
        require(cap.u<target.l,'ceiling')
        print('Inside the rate interval, upper estimate',format(float(cap.u),'.15f'))
    print('The endpoint tests force the sufficient expression below 0.2382295.')
if __name__=='__main__':verify()
