"""Interval checks for moving steps, coalescing multipliers and the printed gap."""
import sys
from pathlib import Path
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Enable assertions.")
sys.path.insert(0, str(Path(__file__).resolve().parent))
from multitilt import Q, Box, exponential, normalizer, cdf


def log_integer(n):
    # log(n) = twice the atanh series at x, with a geometric tail.
    x = F(n-1,n+1)
    assert 0 < x <= F(1,2)
    partial = 2*sum(x**(2*j+1)/(2*j+1) for j in range(120))
    tail = 2*x**241/(241*(1-x*x))
    return Box(Q(partial).lo,Q(partial+tail).hi)


w = log_integer(2)
c = Q(8)/(9*w)
pi = 1/(2*normalizer*normalizer)
damping = exponential(-Q(16)*pi*pi*c*2/900)
assert Q('.63761710') < damping < Q('.63761711')
print("First harmonic ratio", damping)

edge = Q(3)/2*normalizer*exponential(Q(2)/9)*cdf(-Q(2)/3)
assert Q('.18869472') < edge < Q('.18869473')
print("Incoming value at a zero mark",edge)
previous = F("0.23826376374314652446312625184414661")
lower = F("0.23826376374314652447425125184414661")
upper = F(".238263763743146560323563842")
assert lower-previous == F("1.1125e-20")
assert upper-lower < F("3.584932e-17")
print("Lower increase",lower-previous)
print("Width using the printed endpoints",upper-lower)
