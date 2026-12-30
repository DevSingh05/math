"""Exact full-polynomial collision checks for the specified prime degrees.

The main test enumerates fractional-linear permutations directly. It does
not assume the distribution on orders of the tori. Python 3.10+.
"""
from collections import Counter
from fractions import Fraction as F
from math import gcd, isqrt


def divisors(n):
    return [i for i in range(1, n+1) if n % i == 0]


def phi(d):
    return sum(gcd(i, d) == 1 for i in range(1, d+1))


def Q(n):
    return sum(phi(d)**2 for d in divisors(n))


def prime(n):
    return n > 1 and all(n % i for i in range(2, isqrt(n)+1))


def power(n):
    for i in range(2, isqrt(n)+1):
        if n % i == 0:
            while n % i == 0:
                n //= i
            return n == 1
    return True


def good(p):
    if p <= 23 or not prime(p):
        return False
    for s in (-1, 1):
        if power(2*p+s) or not ((p+s) & (p+s-1)):
            return False
        for q in range(2, isqrt(2*p)+1):
            t = q**3
            while t <= 2*p*q:
                if t+s == p*(q+s):
                    return False
                t *= q
    return True


def constants(p):
    m = min(8, min(i for i in divisors(p+1) if i > 2))
    E = 1 - (1-F(1, p*p))/m
    A = 1-E+E/p
    c = F(2, p*(p*p-1))
    I = c*c+F(4, p*p)
    O = F(0)
    for q in [p-1, p+1]:
        I += F(Q(q//2)-1, q*q)
        O += F(Q(q)-Q(q//2), q*q)
    T = (I+O)/2
    assert T == c*c/2 + F(2, p*p) + sum(F(Q(q)-1, 2*q*q)
                                             for q in (p-1, p+1))
    assert O > I
    assert A > F(1, 8) > F(2, p)
    assert A.denominator % p**3 == 0 and T.denominator % p**3 != 0
    assert A != T and max(A, T) < F(1, 2)
    assert 1-F(1,p)+F(1,p*p)-F(1,p**3) > E
    return m, A, I, O, T


def identify(g):
    used = [False]*len(g)
    cycles = []
    for i in range(len(g)):
        if used[i]:
            continue
        j, d = i, 0
        while not used[j]:
            used[j] = True
            j = g[j]
            d += 1
        assert i == j
        cycles.append(d)
    return tuple(sorted(cycles))


def verify(p):
    m, A, I, O, T = constants(p)
    inverse = [p] + [pow(i, -1, p) for i in range(1, p)]
    squares = {i*i % p for i in range(1, p)}
    hist = [Counter(), Counter()]
    # Affine maps x -> a*x+b, determinant a.
    for a in range(1,p):
        for b in range(p):
            g = [(a*i+b) % p for i in range(p)] + [p]
            hist[int(a not in squares)][identify(g)] += 1
    # All remaining maps x -> a+b/(x+c), determinant -b.
    for b in range(1, p):
        counts = hist[int((-b % p) not in squares)]
        vals = [p]+[(b*i) % p for i in inverse[1:]]
        for a in range(p):
            line = [p]+[(a+i) % p for i in vals[1:]]
            for c in range(p):
                counts[identify(line[c:]+line[:c]+[a])] += 1
    size = p*(p*p-1)//2
    empirical = []
    for counts in hist:
        assert sum(counts.values()) == size
        empirical.append(sum(F(v,size)**2 for v in counts.values()))
    assert empirical == [I,O]
    traces = []
    for counts in hist:
        by_value = Counter()
        for cycles, frequency in counts.items():
            by_value[cycles.count(1)-1] += frequency
        traces.append(sum(F(v,size)**2 for v in by_value.values()))
    c,h = F(1,size), F(2,p)
    inner = c*c + h*h + ((1-c-h)**2 + (p*c)**2)/2
    assert traces == [inner,F(1,2)]
    assert F(3,4)-inner/2 > F(1,2)
    if p == 47:
        assert 1-max(A,T) == F(67758,103823)
    if p == 67:
        assert max(A,T) == F(6394670281,22604521104)
    # Count the good lifts directly by projective class.
    central = 1
    translations = p*p-1
    others = (m-1)*p*p
    assert F(central + p*translations + others, m*p**3) == A
    print("prime",p,"m",m,"A",A,"I",I,"O",O,"T",T,"agreement",max(A,T))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    tests = [p for p in range(24,1001) if good(p)]
    print("Number of qualifying primes through 1000",len(tests))
    assert len(tests) == 84
    wins = Counter()
    for p in tests:
        m,A,I,O,T = constants(p)
        wins['A' if A > T else 'T'] += 1
    print("Winners",dict(wins))
    for p in [47,67]:
        assert p in tests
        verify(p)
