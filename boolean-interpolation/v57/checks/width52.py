"""Interval changes and the example with two distinguished segments."""
from fractions import Fraction as Q
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

with redirect_stdout(StringIO()):
    inputs = run_path(str(Path(__file__).with_name("prices.py")))
Box = inputs["Box"]
p = inputs["p"]
new_upper = p-(p-Box(1)/2**76)/(32*(1-Box("6.1991973e-17")))
new_lower = Q("0.23826376374314652443768875184414661")
old_lower = Q("0.23826376374314652442362625184414661")
upper_decimal = Q(".238263763743146560324573")
assert new_lower-old_lower == Q("1.40625e-20")
assert new_lower-old_lower == (Q("9.162e-18")-Q("8.712e-18"))/32
assert upper_decimal-new_lower < Q("3.588689e-17")
assert new_upper < Box(".238263763743146560324573")
print("Lower increase",new_lower-old_lower)
print("Width using the printed endpoints",upper_decimal-new_lower)
print("Upper expression minus printed lower endpoint",(new_upper-Box("0.23826376374314652443768875184414661")).fmt(43))

# With w=log 4 the two tilt factors at the proposed multipliers
# are 1/2 and 2. Stationarity reduces to a ratio of rational numbers.
a = (Q(2,3),Q(1,3))
b = (a[0]/2,2*a[1])
ell = (Q(1,2),Q(3,2))
tau = (Q(9,25*19),Q(18*9,25*19))
assert sum(b)==1 and sum(ell)==2
assert tau[0]/(ell[0]**2*b[0])==tau[1]/(ell[1]**2*b[1])
D = sum(x/y for x,y in zip(tau,ell))
assert D==Q(14,19)*Q(9,25)
assert (1+Q(16,25)/D)/2==Q(215,126)
assert (1+Q(16,9))/2==Q(25,18)
a = (Q(6,7),Q(1,7))
b = (a[0]/2,4*a[1])
ell = (Q(1,2),Q(2))
tau = (Q(9,25)*Q(3,67),Q(9,25)*Q(64,67))
assert sum(b)==1 and sum(ell)==Q(5,2)
assert tau[0]/(ell[0]**2*b[0])==tau[1]/(ell[1]**2*b[1])
D = sum(x/y for x,y in zip(tau,ell))
assert D==Q(38,67)*Q(9,25)
assert (1+Q(16,25)/D)/2==Q(707,342)
print("Exponential rates for split and common segments verified.")
