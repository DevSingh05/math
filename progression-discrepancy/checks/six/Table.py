"""Check each rational coefficient and the margin for signed discrepancies."""
from fractions import Fraction as F
from pathlib import Path
from collections import defaultdict
nodes=sorted(2**i*3**j for i in range(7) for j in range(5))
def wt(t):return F((424,1482,784,1044,784,1482)[t%6],1000)
def parse(r):
    a,b,c,d=r.split()
    return int(a),int(b),F(c),F(d)
rows=list(map(parse,(Path(__file__).with_name('table.txt')).read_text().splitlines()))
def check():
    costs=F(0)
    errors=F(0)
    coeff=defaultdict(F)
    for t,k,w,y in rows:
        assert t in nodes and t*k in nodes and k in [2,3] and w>=1 and y>0
        coeff[t]+=y*w/k**2
        coeff[t*k]+=y
        h=F({2:707107,3:577351}[k],10**6)
        assert h*h*k>1
        z=(1+w)*h-1+F(k%2,k)
        assert z>0
        costs+=y*(1-F(k%2,k*k)+z*z/(w*k+1))
        errors+=y
    assert coeff=={t:wt(t)/t for t in nodes}
    leftover=1-sum(coeff.values())/3
    assert 0<leftover<1
    upper=leftover+costs/3
    print('All',len(rows),'weights verified. Uncovered harmonic weight',leftover)
    print('Budget before error',upper,float(upper))
    assert upper<F(89993,100000) and errors/3+leftover<=1
    B=F(152,125)
    gap=F(657,100)*F(2999,3000)*F(99999,100000)/(2*F(987,100))-B**2*F(89994,100000)/4
    assert gap>F(37,10**6)
    assert 8*B**2<13*F(99999,100000)
    print('Margin',gap,float(gap))
    h=F(847,1000)
    assert 2*10**6*h**129/(129*(1-h*h))<1
    print('Logarithm tail verified.')
if __name__=='__main__':check()
