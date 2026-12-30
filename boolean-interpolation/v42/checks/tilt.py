"""Rational certificate for the comparison of the two biased list constructions."""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
import attain
import supremum
import walk


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def mul(*factors):
    result = [1]
    for factor in factors:
        out = [0]*(len(result)+len(factor)-1)
        for j,x in enumerate(result):
            for k,y in enumerate(factor):
                out[j+k] += x*y
        result = out
    return result


def add(*terms):
    out = [0]*max(map(len,terms))
    for term in terms:
        for i,x in enumerate(term):
            out[i] += x
    return out


def polynomial():
    # Clear (8+2v)^7 in the degree-seven lower Taylor bound for exp(-2B).
    x = [0,F('.798'),1]
    y = [8,2]
    e = add(*(mul([F((-1)**j,factorial(j))], *([x]*j), *([y]*(7-j)))
              for j in range(8)))
    a = [1,F('.455')]
    b = [1,F('.73'),-F('.08')]
    poly = add(mul(e,[1,F('.797')],a,a),mul([-1,-F(1,8)],b,b,*([y]*7)))
    n = len(poly)-1
    coeffs = [sum(poly[i]*3**i*F(comb(j,i),comb(n,i)) for i in range(j+1))
              for j in range(n+1)]
    check(n==17 and coeffs[0]==0 and min(coeffs[1:])>8234, 'Bernstein bound')
    print('Bernstein coefficients after constant term all exceed 8234')


def shift_constants():
    def arctan(t):
        lower = sum(F((-1)**j,(2*j+1)*t**(2*j+1)) for j in range(10))
        return lower, lower+F(1,21*t**21)
    a,b = arctan(5)
    c,d = arctan(239)
    low,high = 16*a-4*d,16*b-4*c
    check(F('.79788')**2*high<2<F('.79789')**2*low, 'normal mean')
    check(F('.79789')**2+F('.455')*F('.79789')<1, 'Riccati sign')
    log2low = sum(F(2,(2*j+1)*3**(2*j+1)) for j in range(9))
    check(2*high<F('2.50663')**2, 'normalization')
    mills = F(8,65)*F(attain.exponential(-32,1)[0],attain.S)/F('2.50663')
    new = F('3.679e-8')
    check(new**2*F('1.000001')**2<low*log2low*(1-F('4e-14'))*mills,
          'entropy slack')
    print('normal mean, Riccati signs and entropy slack verified')


def values():
    c0,c1 = F('3.67e-8'),F('3.679e-8')
    A,S,D = attain.A,attain.S,attain.D
    lower = 0
    for size,length in zip(attain.masses(),attain.LENGTHS):
        v = F(length,A)-4
        check(0<=v<F('2.7'), 'lower table length')
        h = 1+F('.73')*v-F('.08')*v*v
        lower += size*attain.exponential(16*A-12*length,A)[0]*h
    lower *= 8*c1/(D*S)
    old = sum(size*attain.exponential(16*A-12*length,A)[1]
              for size,length in zip(supremum.masses(),supremum.LENGTHS))
    old = F(old,D*S) + F(81*attain.exponential(-80,1)[1],S)
    # Beyond mass 81, e^{16-12s} has integral at most (24/23)exp(-76).
    old += F(2*attain.exponential(-76,1)[1],S)
    old *= 8*c0/(1-8*c0)
    # Convert from intensities to fractions.
    new_fraction = (1-F('1e-12'))*lower*(1-lower/2)
    extra_fraction = new_fraction-old
    eta = F('3.03007204323e-17')+new_fraction
    (p,P),_ = walk.width_precision()
    improved = p*extra_fraction/32
    upper = P*(1-1/(32*(1-eta)))
    with localcontext() as ctx:
        ctx.prec=46
        for k,value in [('New intensity gain lower',lower),('Old intensity gain upper',old),
                        ('New fraction gain over original lists',new_fraction),
                        ('New fraction gain over biased version',extra_fraction),
                        ('Available fraction',eta),('Upper decrease from original',p*new_fraction/32),
                        ('Upper decrease from biased version',improved),('Upper',upper)]:
            print(k,Decimal(value.numerator)/Decimal(value.denominator))
    check(F('4.72948961471856e-24')<lower<1,'new intensity')
    check(old<F('4.25754018395996e-24'),'old intensity')
    check(new_fraction>F('4.72948e-24') and extra_fraction>F('4.71949e-25'),
          'available fraction gains')
    check(eta>F('3.03007251617896e-17'),'available fraction')
    check(improved>F('3.62736e-27'),'strict improvement')
    check(upper<F('.23826376374314656056814913385'),'upper expression')


if __name__=='__main__':
    polynomial()
    shift_constants()
    values()
    if '--full' in sys.argv:
        attain.verify(attain.panels(),attain.LENGTHS,tuple(attain.masses()))
        supremum.verify(supremum.LENGTHS,tuple(supremum.masses()))
