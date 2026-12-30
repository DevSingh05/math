"""Finite checks of the quotient rank argument and numerical examples."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from fixed import require, normal_tail
from sampling import log2_bounds


def verify_examples():
    r0, r1 = normal_tail()
    for q, p in ((2, F('0.5033130553375')), (4, F('0.2540649437821'))):
        def difference(x):
            a, b = log2_bounds(q*x)
            c, d = log2_bounds(q*(1-x)/(q-1))
            l = q.bit_length()-1
            return x*a+(1-x)*c-r1*l, x*b+(1-x)*d-r0*l
        err = F(1, 10**12)
        require(difference(p-err)[1] < 0 < difference(p+err)[0], 'entropy root')
        approx = F(63, 64)*(1-p)
        target = F('0.48892621' if q == 2 else '0.73427982')
        require(abs(approx-target)+err < F(5, 10**9), 'width illustration')
        print('q =',q, 'union limit rounds to %.8f at width 1/64' % float(target))


def span(basis):
    c = {0}
    for v in basis:
        c |= {u ^ v for u in c}
    return c


def check_pair(n, m, low):
    require(low <= m, 'nesting')
    masks = range(1 << n)
    b = [(len({x & mask for x in m}) // len({x & mask for x in low})).bit_length()-1
         for mask in masks]
    for mask in masks:
        for j in range(n):
            require(b[mask | (1<<j)] - b[mask] in (0,1), 'increment')
    classes = {min(x ^ y for y in low) for x in m}
    for rows in (1, 2):
        q = 1 << rows
        # theta = 1/(sqrt(q)+1) gives s=1/2. For q=2 instead
        # use theta=1/3 and check the first comparison only.
        theta = F(1,3)
        cost = F(0)
        counts = [0]*len(masks)
        for c in product(classes, repeat=rows):
            supports = {0}
            for a in c:
                supports = {b0 | (a ^ y) for y in low for b0 in supports}
            cost += theta**min(u.bit_count() for u in supports)
            for mask in masks:
                counts[mask] += any((u & mask)==0 for u in supports)
        size = len(classes)**rows
        require(all(counts[t] * q**b[t] == size for t in masks), 'quotient image')
        moment = sum((1-theta)**t.bit_count() * theta**(n-t.bit_count()) * F(1,q**b[t])
                     for t in masks)
        require(cost/size <= moment, 'erased positions inequality')
        if q==4:
            require(moment**len(masks)*q**sum(b) <= 1, 'logarithm comparison')


def small_checks():
    cases = 0
    for w in [1,2,3]:
        n = 1 << w
        layers = []
        for d in range(-1,min(w,1 if w==3 else w)+1):
            generators = [sum(1<<x for x in range(n) if x & i == i)
                          for i in range(n) if i.bit_count() <= d]
            layers.append(span(generators))
        for j,m in enumerate(layers):
            for low in layers[:j+1]:
                check_pair(n,m,low)
                cases += 2
    print(cases,'one- and two-row nested code checks passed')


if __name__ == '__main__':
    verify_examples()
    small_checks()
