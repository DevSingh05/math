"""Check the tilted score tail bound by rational arithmetic."""
from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def lower(x):
    assert 0 <= x <= 50
    return sum(x**j / factorial(j) for j in range(161))


def upper(x):
    # Subsequent ratios are less than one half.
    return lower(x) + 2*x**161 / factorial(161)


D = Q('8.9')
z = Q('3.775')
a = Q('15.48')
h = Q('0.07')
v = Q('1.29')
assert (a-z-4)**2 < 3*D**2/4 < (z+4)**2
assert a-v > 14
assert Q('.06')**2 < h*h*3/4
moment = 1+Q('.000065')*(upper(a*v)-1)/(lower(8*v)-1)
assert moment < Q('2.7')
# phi(0)<.4 follows from pi>25/8, also checked in the price calculation.
exponent = (a*a-D*D)/2-Q('4.2')*D
cost = h/(D-h)*Q('.4')*Q('2.7')/14/lower(exponent)
assert cost < Q('2.2e-22')
print("Tilted score moment, ceiling in thousandths", -(-moment*1000//1))
print("Right tail per unit weight, ceiling in units of 10^-26", -(-cost*10**26//1))
