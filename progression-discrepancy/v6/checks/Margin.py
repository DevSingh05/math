"""Exact arithmetic for Section 14 of the sixth edition."""
from fractions import Fraction as F

charge=F(27393,4000)
pi_hi=F("9.86960441")
pi_lo=F("9.869604")
row=F("0.876827")
eps=F(1,10**9)
B=F("1.25805")
lost=65*eps
if not __debug__: raise RuntimeError("Assertions required")
assert (64*F(1,10**10))**2 < eps/200
assert 8*B**2 < 13*(1-eps)
assert B**2*(F(1,4)+6*F(1,10**6)) < F(2,5)*(1-eps)
margin=(1-eps)*(1-lost)*charge/(2*pi_hi)-B**2*(row+eps)/4
assert margin>80*eps
assert charge/(2*pi_lo)<F("1.258051")**2*row/4
print("Reserved-mass margin",margin)
A=4100000000
n=F(17,1000)
assert n*F("1.4")-F(".025") <= -F(".001")
assert F(2,5)*n/A > F(165,10**14) > 8*F(2,10**13)
high=F(2,5)*4*pi_hi*F("1.001")**2*F(".063")
low=64*eps*(n-F(1,10000))*A/4
assert low>F("1.1") and high<1
print("For log X at least 10000, retained hit coefficient at least",low)
print("For the stated harmonic bound, good hit coefficient at most",high)
