"""Reproduce the dense example, the small-cell test and the new interval."""
import sys
from pathlib import Path
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Enable assertions.")
sys.path.insert(0, str(Path(__file__).resolve().parent))
from multitilt import Q, Box, exponential, normalizer


def log_integer(n):
    # log(n) = twice the atanh series at x, with a geometric tail.
    x = F(n-1,n+1)
    assert 0 < x <= F(1,2)
    partial = 2*sum(x**(2*j+1)/(2*j+1) for j in range(120))
    tail = 2*x**241/(241*(1-x*x))
    return Box(Q(partial).lo,Q(partial+tail).hi)


x = Q('.4')
assert Q(1)/2 - normalizer*(x-x*x*x/6) < Q('.35')
assert 4*Q('.35')*Q('.35') < Q(1)/2
assert 2*Q('.8')*normalizer > Q(1)/2

r, s, u, sd = map(Q, ('.8', '.6', '.36', '.48'))
mu = (log_integer(2)+log_integer(3))/2
diff = log_integer(3)-log_integer(2)
var = diff*diff/4
eta = r/(u*u)
c = r*eta/(2*mu)
a = 2*mu+1/c
z = 1/(2*c)+1+2*mu+a*a*c*var/(2*mu*mu)
value = 2*normalizer*normalizer*exponential(z)/(eta*eta*u*sd*mu)
assert Q('1.46418057')<value<Q('1.46418058')
print("Leading factor for the nonlattice example",value)
previous = F("0.23826376374314652445222000184414661")
lower = F("0.23826376374314652445518875184414661")
upper = F(".238263763743146560323763")
assert lower-previous==F("2.96875e-21")
assert upper-lower<F("3.586858e-17")
print("Lower increase",lower-previous)
print("Width using the printed bounds",upper-lower)
