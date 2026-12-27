"""Rational enclosures for the sharp Steiner paper. Python 3, no dependencies."""
from fractions import Fraction as F

def check(condition):
    if not condition:
        raise ArithmeticError("A margin failed")

def atan_lower_upper(x):
    # Alternating terms bound arctan(x) for 0 < x < 1.
    lower = sum((-1)**i * x**(2*i+1) / (2*i+1) for i in range(8))
    return lower, lower + x**17/17

f, g = atan_lower_upper(F(1,5))
j, h = atan_lower_upper(F(1,239))
pi0, pi1 = F("3.1415"), F("3.1416")
check(pi0 < 16*f-4*h < 16*g-4*j < pi1)  # Machin's identity
s0, s1 = F("1.73205"), F("1.73206")
r0, r1 = F("1.41421"), F("1.41422")
check(s0*s0 < 3 < s1*s1 and r0*r0 < 2 < r1*r1)
x0, x1 = F(".57735"), F(".57736")
check(3*x0*x0 < 1 < 3*x1*x1)
p0, p1, a0, a1 = map(F, [".0340",".0341",".2588",".2589"])
check((1-p1)**2 < (2+s0)/4 < (2+s1)/4 < (1-p0)**2)
check(a0**2 < (2-s1)/4 < (2-s0)/4 < a1**2)
b = F(1,4)
k1 = p1*(1+b)**2
z = F(".327")
check(2*k1 < z*z)

check(2-s1 + F(1,6) > 12*p1)
check(1-4*p1-F(1,9)>0)
lower2 = x0-b-4*p1*x1*F(4,3)-2*k1*F(4,3)*(1-b*x0)/(x0+b)**3
check(lower2 > F(".007"))
check(1-s1/2>2*p1)
check(40*p1 == F("1.364"))
check(F("1.5")-40*p1-z/4>0)
check(-pi0*a0 + 2*k1/b < -F(".38"))
check(4*p1*x1-a0*pi0/3+2*k1/(x0+b)<-F(".06"))
check(4*p1*s1+a1*pi1/3+2*k1/(s0+b)<F(".57")<s0/2)
check(4*p1+a1<F(".40"))
check((x0-b)*(1+s0/2)/2>F(".30")>F(".164")>z/2)

check(r0-1-pi1**2/32 > F(".1"))
check((1+(4/pi0-1)/3)**3 < F("1.15")**2)
check(pi1/3 < F("1.024")**2)
check(pi0 > F("1.6")**2/27)
check(-2*(r0-1)-F(".2")+F("1.024")*F("1.15") < F(".15"))
check(F(".2")-F(".8")/3-F("1.024")*F(".30") < -F(".37"))
upper = 1+2*r1+F(".15")**2/(4*F(".37"))
check(upper<F("3.845")<4-4*p1)
print("All tested bounds hold with rational arithmetic.")
print("Lower bound on H''(pi/6):", lower2)
print("Upper bound on spherical estimate:", upper)
