"""Independent finite checks for the window identities; standard library only."""
from fractions import Fraction as Q
from math import comb, isqrt


def primes(k):
    return [p for p in range(k//2+1, k+1)
            if p >= 2 and all(p % d for d in range(2, isqrt(p)+1))]


def profile(t):
    def H(s):
        m, v = int(s), int(2*s)
        return m-Q(v, 2)+s*sum((Q(1,j) for j in range(m+1,v+1)), Q())
    return H(t)-H(t-1)-Q(1,2)


def run():
    for k in range(3,33):
        for n in range(2*k,k*k):
            value = comb(n,k)
            for p in primes(k):
                units = n%p < k-p
                higher = n//p%p == 0
                # Here n<k^2, k/2<p<=k, so k has two digits and high digit 1.
                assert (value%p == 0) == (units or higher)
    for k in range(10,260):
        points = primes(k)
        for h in range(k//2+1):
            n = 2*k+h
            actual = {p for p in points if n%p < k-p}
            predicted = {p for p in points if 4*p <= n or (k+h < 2*p and 3*p <= n)}
            assert actual == predicted
    assert profile(Q(2)) == Q(1,6) and profile(Q(5,2)) == Q(5,24)
    for m in range(2,80):
        assert profile(Q(m+1))-profile(Q(m)) == Q(1,2*m*(2*m-1)*(2*m+1))
        assert profile(m+Q(3,2))-profile(m+Q(1,2)) == -Q(1,4*m*(m+1)*(2*m+1))
    print("Binomial divisibility, both local intervals and both extremal differences verified.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    run()
