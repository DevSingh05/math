"""Rational enclosures for the two decision thresholds and periodic factors."""
from fractions import Fraction as F
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions.")

sys.path.insert(0, str(Path(__file__).resolve().parent))
from multitilt import Box, Q, cdf, exponential, root

# Enclose log 2 by the power series of twice atanh(1/3).
lower = 2*sum(F(1,(2*i+1)*3**(2*i+1)) for i in range(60))
upper = lower+F(9,4*121*3**121)
t = Box(Q(lower).lo,Q(upper).hi)
b = Q(4)/3
sd = root(2*b*b*t)

def profile(d):
    m = (d+2)*t
    return 2*(cdf(m/sd)+exponential(m+sd*sd/2)*cdf(-m/sd-sd))-1

left,right = Q('-3.334522'), Q('-3.334521')
assert profile(left)<0 and profile(right)>0
print("One segment, G at bounding offsets",profile(left),profile(right))
nested = -2-1/t
assert Q('-3.442696')<nested<Q('-3.442695')
print("Two segments, zero of G",nested)
ratio = 2/(exponential(1)*t)
assert Q('1.06147')<ratio<Q('1.06148')
print("Two segments, maximum divided by minimum",ratio)

def psi(y):
    assert profile(-5-y)<0
    total=Q(0)
    for j in range(-4,11):
        v=profile(j-y)
        assert v>0 or v<0
        if v>0:
            total+=exponential((y-j)*t)*v
    # All subsequent profile values lie between the last value and one.
    tail=exponential((y-10)*t)
    return total+tail*Box(v.lo,Q(1).hi)

p,r=psi(Q(0)),psi(Q(3)/8)
print("One segment, Psi at 0 and 3/8",p,r)
assert p>Q('1.05')*r and r>0
