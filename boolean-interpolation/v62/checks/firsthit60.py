"""Bounds for the first-hit variational comparison. Run python3 -IB firsthit60.py."""
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
from fractions import Fraction as F
from runpy import run_path

if not __debug__:
    raise RuntimeError("Assertions required.")

with redirect_stdout(StringIO()):
    prev = run_path(str(Path(__file__).with_name("transport59.py")))
B, p, R, root, tail, decay = (prev[key] for key in
                               ('B','p','R','root','tail','decay'))
ln2 = prev['env']['ln2']
log = prev['env']['log']

def phi(x):
    return decay(F(x)**2/2)/root

def log2(x):
    a = F(x)
    n = 0
    while a < 1:
        a *= 2
        n -= 1
    while a > 2:
        a /= 2
        n += 1
    return n + log(a)/ln2

def entropy(x):
    x = F(x)
    return -x*log2(x)-(1-x)*log2(1-x)

assert B('.245') < p < B('.25')
assert R < B('.000032')
assert 1/root < B('.399') and phi(1) > B('.24')
assert tail(1) < B('.24')
assert 2*B('.01')*B('.01')/ln2 > R
assert 2-entropy('.02')-B('.98')*log2(3) > B('.25')+R
assert decay(F('4.5')) < B('.012')
assert ln2/8 < B('.6')*B('.6')
assert phi(3)*phi(3)*(4+F(1,4)) < B('.3')*B('.3')*9*phi(4)
assert (1-decay(4))*(p-B('.001')) > B('.18')
assert ln2*B(50) < B(36)
assert entropy(F(1,8)) > B('.5')
assert log2(7)>2
assert ln2*ln2 > F(27,4)*decay(3)
# For y >= 7 the two squared normal-density majorants decrease.
sq = ln2*(7+F(1,7))*phi(7)/(4*B('.24')*B('.24'))
assert sq < B('1e-8')
assert sq*64 < B('1e-6')*B('.24')*B('.24')
assert (1-F('.0001'))**2*F(1,4)*2-F('.625')*F('.001')>F('.49')
assert F('.49')/125>F('.003')
assert 56*decay(F('16.5')) < F('.0001')*8*F('.24')**2
assert B('.003')*(1-5*R)-2*R > B('.002')
assert p-5*R/4>B('.23') and 1-5*R>B('.25')
print('Reward, derivative and strict concavity estimates verified')

delta = B('.0175')*B('3.66e-8')*2*phi(0)*decay(32)
delta *= (1-decay(F(277,16)))*16/277
assert delta>B('3.5e-25')
gain = B('3.5e-25')*p/32
assert gain>B('2.6e-27')
upper = prev['new_upper']-B('2.6e-27')
assert upper<B('.238263763743146554415218068')
print('Lower bound on the exponent gain',delta.fmt(43))
print('Guaranteed gain over Theorem 185 exceeds',gain.fmt(43))
print('Upper bound using the weaker rounded gain',upper.fmt(45))

# Allowing for earlier hits on the same flat.
assert decay(F('16.5')) < B('1e-7')
assert B('.25')*(1-R)>B('.24')
assert 1/(B('.24')-R)<5
assert 2*(1-F('1e-7'))*(1-5*R) > B('1.999')
assert B('1.999')*(1-5*R)>B('1.99')
assert (1+5*R)*ln2/2 < F('.59')**2
assert 5*R+tail(7)<B('.001')
assert F('.59') < B('3.5')*ln2*F('.49')/2
assert F('1.99')/F('3.5')>F('.56')
assert 1/(1-4*R)<B('1.12')
assert phi(4)>B('.000133') and decay(24)>B('3.77e-11')
assert tail(8)>B('2.48e-8')*B('2.48e-8')
assert 1-23*decay(22)>B('.999')
extra=F('19.5')*F('.000133')**2*F('3.77e-11')*F('2.48e-8')*F('.999')/484
assert extra>F('6.65e-28') and F('6.65e-28')*F('.244')/32>F('5e-30')
assert p-5*R/4>B('.244')
print('Shortened rank comparison verified')
