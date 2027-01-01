"""Normal comparisons for the two tests per list."""
import sys
from pathlib import Path
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Enable assertions.")

sys.path.insert(0, str(Path(__file__).resolve().parent))
from multitilt import Q, cdf, normalizer, exponential

# An upper bound on log(2) from 2 atanh(1/3).
log_hi = 2*sum(F(1,(2*i+1)*3**(2*i+1)) for i in range(12))+F(9,4*25*3**25)
r, s = Q('.8'), Q('.6')
drop = r-s*Q(log_hi)/(2*normalizer)
assert drop > Q('.278')
print("Lower bound for the drop after the first row",drop)

for n, bound in enumerate(('.78', '.93', '.99'),2):
    x = r*(n-1)
    assert cdf(x)>Q(bound)
    if n==2:
        analytic = Q(1)/2+normalizer*(x-x*x*x/6)
    else:
        analytic = 1-normalizer*exponential(-x*x/2)/x
    assert analytic>Q(bound)
    margin = Q(bound)-(s/r)*n*normalizer*normalizer-Q(1)/2
    assert margin>0
    print(n,"hits, lower bound for the excess over 1/2",margin)

assert 2*cdf(-r)<Q(1)/2
print("First tail ratio is below one.")
