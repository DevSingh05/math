"""Finite quotient, path and rank checks with rational threshold bounds. Standard library only."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, isqrt, prod
from random import Random


def need(test, name):
    if not test:
        raise ArithmeticError(name)


def alternating(term, n):
    # Consecutive partial sums bound all three alternating series below.
    x = sum(term(j) for j in range(n))
    return sorted((x, x + term(n)))


def tail():
    # Machin's identity, then the integral of exp(-x^2/2) from 0 to 4.
    def tangent(x):
        return alternating(lambda i: Q((-1)**i, (2*i+1)*x**(2*i+1)), 25)
    a, b = tangent(5), tangent(239)
    pi = [16*a[i]-4*b[1-i] for i in [0, 1]]
    scale = 10**37
    root = [Q(isqrt(int(2*pi[i]*scale**2))+i, scale) for i in [0, 1]]
    # The ratios of consecutive absolute terms are below one from i=7.
    integ = alternating(lambda i: Q(4*(-8)**i, factorial(i)*(2*i+1)), 83)
    return [Q(1, 2)-integ[1-i]/root[i] for i in [0, 1]]


def ln_between_one_two(x):
    need(1 <= x <= 2, "logarithm argument")
    y = (x-1)/(x+1)
    terms = 32
    low = 2*sum(y**(2*i+1)/(2*i+1) for i in range(terms))
    high = low + 2*y**(2*terms+1)/((2*terms+1)*(1-y*y))
    return low, high


ln2 = ln_between_one_two(Q(2))


@lru_cache(None)
def log(x, side):
    n = 0
    while x < 1:
        x *= 2
        n -= 1
    while x >= 2:
        x /= 2
        n += 1
    return n + ln_between_one_two(x)[side]/ln2[1-side]


def h(x, i):
    return -x*log(x, 1-i) - (1-x)*log(1-x, 1-i)


def numbers():
    R = tail()
    p = [Q(x) for x in ('.245949691605828', '.245949691605830')]
    for i in (0, 1):
        v = h(p[i], 1-i)+(1-p[i])*log(Q(3), 1-i)-2*(1-R[1-i])
        need((2*i-1)*v > 0 and p[i] < Q(1, 4), "entropy root")
    # h(x) increases below 1/2, and thresholds decrease with R.
    trans = [2*R[i]-1+h((1+2*p[i])/3, i) for i in (0, 1)]
    low = [log(4*(1-p[1-i])/3, i)-R[1-i] for i in (0, 1)]
    high = [1-R[1-i] for i in (0, 1)]
    lam = [(1-4*x)/3 for x in reversed(p)]
    need(0 < R[0] < R[1] < trans[0] < trans[1] < lam[0] < lam[1]
         < low[0] < low[1] < high[0] < high[1] < 1, "threshold order")

    def show(name, xs, left, right):
        need(Q(left) < xs[0] <= xs[1] < Q(right), name)
        print(name, "in", "("+left+", "+right+")")

    def theta(s):
        return [(s[i]-R[1-i])/(1-R[1-i]) for i in (0, 1)]

    show("R", R, ".00003167124183311", ".00003167124183313")
    show("p", p, ".245949691605827", ".245949691605831")
    show("transition", trans, ".00004230468416", ".00004230468419")
    show("sampling low", theta(low), ".00770708579388", ".00770708579390")
    show("sampling high", theta(high), ".99996832775506", ".99996832775508")


def basis(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length()-1
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return [pivots[i] for i in sorted(pivots, reverse=True)]


def coset(rows, x):
    for y in rows:
        x = min(x, x ^ y)
    return x


@lru_cache(None)
def monomials(m):
    return [sum(1 << u for u in range(1 << m) if u & mask == mask)
            for mask in range(1 << m)]


def code(m, d):
    return [v for mask, v in enumerate(monomials(m)) if mask.bit_count() <= d]


def dim(m, d):
    return sum(comb(m, k) for k in range(min(d, m)+1))


def products(m, b, d):
    return [v << (i << (m-b)) for i in range(1 << b)
            for v in code(m-b, d-b//2)]


def dimensions():
    tests = 0
    for m in range(1, 10):
        for b in range(m+1):
            a = m-b
            for d in range(-1, m+1):
                g = code(m, d)
                other = products(m, b, d)
                # Count intersections by actual binary elimination, and
                # separately by selector degrees. Check both directions.
                shared = len(g)+len(other)-len(basis(g+other))
                D = dim(a, d-b//2)
                for sign, total in [(1, len(g)), (-1, len(other))]:
                    diff = sum(comb(b, j)*max(0, sign*(dim(a, d-j)-D))
                               for j in range(b+1))
                    need(total-shared == diff, "product dimension difference")
                    tests += 1
    print("directed dimension checks", tests)


def entropy_ratio(hist):
    # For total integer mass n, return 2^(n H).
    n = sum(hist.values())
    return Q(n**n, prod(x**x for x in hist.values() if x))


def exact_comparison():
    rng = Random(592229)
    cases, tight = 0, 0
    for m in range(2, 7):
        for b in range(1, m):
            n = 1 << (m-b)
            for j, d in combinations(range(-1, m+1), 2):
                l, g = code(m, j), code(m, d)
                c0, c1 = products(m, b, j), products(m, b, d)
                error = len(basis(l+c0))-len(l)+len(basis(g+c1))-len(c1)
                labels = [basis(code(m-b, k-b//2)) for k in (j, d)]
                l = basis(l)
                grid = Counter()
                local = [[Counter(), Counter()] for _ in range(1 << b)]
                for _ in range(27):
                    pair = [0, 0]
                    for v in g:
                        r = rng.randrange(4)
                        for h0 in (0, 1):
                            if (r >> h0) & 1:
                                pair[h0] ^= v
                    mass = rng.randrange(1, 8)
                    grid[tuple(coset(l, x) for x in pair)] += mass
                    for k, block in enumerate(local):
                        sl = [(x >> (n*k)) & ((1 << n)-1) for x in pair]
                        for h0, sub in enumerate(labels):
                            block[h0][tuple(coset(sub, x) for x in sl)] += mass
                left = entropy_ratio(grid)
                right = prod(entropy_ratio(lo)/entropy_ratio(hi)
                             for lo, hi in local)
                right *= 1 << (2*error*sum(grid.values()))
                need(left <= right, "two-quotient entropy comparison")
                cases += 1
                tight += (left == right)
    print("quotient entropy checks", cases, "tight", tight)


if __name__ == "__main__":
    numbers()
    dimensions()
    exact_comparison()


def width_precision():
    """A second Gaussian computation via consecutive Mills convergents."""
    def arctan_reciprocal(x):
        return alternating(lambda i: Q((-1)**i, (2*i+1)*x**(2*i+1)), 70)

    a, b = arctan_reciprocal(5), arctan_reciprocal(239)
    pi = [16*a[i]-4*b[1-i] for i in [0, 1]]
    scale = 10**85
    inverse_e = alternating(lambda i: Q((-1)**i, factorial(i)), 75)

    def mills(x2):
        # I_j = integral t^j exp(-xt-t^2/2) on the positive half-line.
        # x I_0+I_1=1, x I_j+I_{j+1}=j I_{j-1}. Each recursive map is
        # decreasing on nonnegative tails, so adjacent truncations bound.
        def value(k):
            t = Q(0)
            for j in range(k, 0, -1):
                t = Q(j, x2)/(1+t)
            return 1/(1+t)
        rat = sorted([value(700), value(701)])
        root = [Q(isqrt(int(2*x2*pi[i]*scale**2))+i, scale) for i in (0, 1)]
        return [rat[i]*inverse_e[i]**(x2//2)/root[1-i] for i in (0, 1)]

    @lru_cache(None)
    def logarithm(x, i):
        if x < 1:
            return -logarithm(1/x, 1-i)
        need(x <= 2, "calibrated logarithm")
        y = (x-1)/(x+1)
        s = 2*sum(y**(2*j+1)/(2*j+1) for j in range(86))
        return s + i*2*y**173/(173*(1-y*y))

    R = mills(16)
    p = [Q('.2459496916058287079236524610350489888196952373145834')+Q(i, 10**52)
         for i in (0, 1)]
    for i, v in enumerate(p):
        error = 2*R[1-i]*logarithm(Q(2), 1-i)-v*logarithm(4*v, i)
        error -= (1-v)*logarithm(4*(1-v)/3, i)
        need((2*i-1)*error > 0, "root sign")
    old = [v*31/32 for v in p]
    def bracket(name, xs, left, right):
        need(Q(left) < xs[0] <= xs[1] < Q(right), name)
        print(name, "in", "("+left+", "+right+")")

    bracket("old upper", old, ".23826376374314656080103832162770370791",
            ".23826376374314656080103832162770370792")
    return p, old


def bridge_constants():
    p, old = width_precision()
    # Bound exp(64) via a positive Taylor sum and a geometric tail majorant.
    terms = 291
    low = sum(Q(64**i, factorial(i)) for i in range(terms))
    high = low + Q(64**terms, factorial(terms))/(1-Q(64, terms+1))
    eta = [1/high, 1/low]
    gain = [p[i]*eta[i]/(32*(1-eta[i])) for i in (0, 1)]
    new = [p[i]*(1-1/(32*(1-eta[1-i]))) for i in (0, 1)]
    need(new[1] < old[0], "strict improvement")
    for name, values, left, right in [
        ("walk fraction", eta, "1.6038108905486378529e-28", "1.6038108905486378530e-28"),
        ("walk gain", gain, "1.2326774810140843124e-30", "1.2326774810140843125e-30"),
        ("walk upper", new, ".23826376374314656080103832162647103043",
         ".23826376374314656080103832162647103044")]:
        need(Q(left) < values[0] < values[1] < Q(right), name)
        print(name, "in", "("+left+", "+right+")")


def hit(x, m, height):
    y = 0
    for t in range(m):
        y += 2*((x >> t) & 1)-1
        if y == height:
            return t+1
    return m+1


def walk():
    rng = Random(88173)
    checks = Counter()
    for m in range(1, 14):
        grid = range(1 << m)
        for h in range(1, m+1):
            positive = [hit(x, m, h) for x in grid]
            negative = [hit(x, m, -h) for x in grid]
            totals = Counter(x.bit_count() for x in grid if positive[x] <= m)
            for d in range(m+1):
                if 2*d-m < h:
                    need(totals[d] == comb(m, m-d+h), "reflection count")
                    checks["reflection"] += 1
            if m > 7:
                continue
            for cutoff in range(h, m+1):
                E = sum(1 << x for x in grid if negative[x] <= cutoff)
                for J in grid:
                    if positive[J] <= cutoff:
                        support = sum(1 << x for x in grid if not (x & J))
                        need((support & E) == support, "complementary lift")
                        checks["supports"] += 1
                groups = {}
                for x in grid:
                    t = negative[x]
                    if t <= cutoff:
                        key = (t, x & ((1 << t)-1))
                        groups[key] = groups.get(key, 0) | (1 << x)
                for d in range(m+1):
                    gen = code(m, d)
                    for sample in [E, E & rng.getrandbits(1 << m)]:
                        rank = len(basis(v & sample for v in gen))
                        diagonal = 0
                        for (t, K), positions in groups.items():
                            mask = positions & sample
                            suffix = code(m-t, d-K.bit_count())
                            lifted = [sum(1 << ((j << t) | K) for j in range(1 << (m-t))
                                          if (v >> j) & 1) for v in suffix]
                            subrank = len(basis(v & mask for v in lifted))
                            need((subrank << (m-t)) >= len(suffix)*mask.bit_count(),
                                 "suffix density")
                            diagonal += subrank
                        need(rank >= diagonal, "prefix triangularity")
                        checks["rank"] += 1
    print("walk checks", dict(checks))


if __name__ == "__main__":
    bridge_constants()
    walk()
