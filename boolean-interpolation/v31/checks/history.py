"""Check the history contribution in the two conditional tails."""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
import attain
import supremum
import walk
import tilt


def check(test, label):
    if not test:
        raise ArithmeticError(label)


c = F('3.679e-8')


def h(v):
    return 1+F('.73')*v-F('.08')*v*v


def majorant(v):
    return h(v) if v <= 3 else h(3)+F('.25')*(v-3)


def compare():
    check(F('.98')+F('.205')**2/F('.24') < F('1.2'), 'derivative')
    scale = 1/(1-c/4)
    check(scale < F('1.000001'), 'effective shift factor')
    check(scale*c < F('1e-7') < F(8,15), 'weight monotonicity and bias')
    check(F(attain.exponential(-24,10)[1],attain.S)<F(1,4), 'extension cutoff')
    A,S,D = attain.A,attain.S,attain.D
    new = old = 0
    for size,length in zip(attain.masses(),attain.LENGTHS):
        v=F(length,A)-4
        check(0<=v<F('2.7'),'lower length')
        new += size*attain.exponential(16*A-12*length,A)[0]*h(v)*(1+v/4)
    new *= 8*c/(D*S)
    for size,length in zip(supremum.masses(),supremum.LENGTHS):
        v=F(length,A)-4
        check(v>=0,'upper length')
        old += size*attain.exponential(16*A-12*length,A)[1]*majorant(v)
    old = old/(D*S)
    # The extension through mass 81 uses length in [8,8.2]. Thereafter use e^s.
    check(majorant(F('4.2'))<3, 'extension factor')
    old += F(81*3*attain.exponential(-80,1)[1],S)
    old += F(2*attain.exponential(-68,1)[1],S)
    old *= 8*c/(1-8*c)
    frac = (1-F('1e-12'))*new*(1-new/2)
    gain = frac-old
    eta = F('3.03007204323e-17')+frac
    from contextlib import redirect_stdout
    from io import StringIO
    with redirect_stdout(StringIO()):
        (p,P),_ = walk.width_precision()
    drop = p*gain/32
    upper = P*(1-1/(32*(1-eta)))
    with localcontext() as ctx:
        ctx.prec=54
        for label,x in [('new intensity gain lower',new),('old intensity gain upper',old),
                        ('new fraction gain over original',frac),('new fraction gain over Section 41',gain),
                        ('available fraction',eta),('decrease from Section 41',drop),('upper expression',upper)]:
            print(label,Decimal(x.numerator)/Decimal(x.denominator))
    check(0<old<frac<1 and old<F('4.729492548248e-24'), 'old bound')
    check(frac>F('4.91855415758e-24') and gain>F('1.89061609e-25'), 'fraction gains')
    check(eta>F('3.03007253508541e-17'), 'available fraction')
    check(drop>F('1.45311389e-27'), 'width improvement')
    check(upper<F('.238263763743146560568149132395'), 'upper expression')


if __name__ == '__main__':
    tilt.polynomial()
    tilt.shift_constants()
    compare()
    if '--full' in sys.argv:
        attain.verify(attain.panels(),attain.LENGTHS,tuple(attain.masses()))
        supremum.verify(supremum.LENGTHS,tuple(supremum.masses()))
