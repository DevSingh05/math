"""Check the two counterexamples to N(8) = 5 in Zhi-Wei Sun's conjecture in OEIS A234359.

Claim: for n = 35408 and n = 39280, the number 8^phi(k) + 8^(phi(n-k)/2) - 1 is composite for every 2 < k < n-2.

The files n35408.txt and n39280.txt list every distinct exponent pair (x, y) = (phi(k), phi(n-k)/2) with a reason f:
  f > 1 : f is a prime factor of 8^x + 8^y - 1
  f = -1: with g = gcd(x, y) and t = 8^g, t^2 - t + 1 is a proper factor (the exponents x/g, y/g are 1 and 5 mod 6)
  f = 0 : the number fails a Fermat test, so it is composite, but no factor is known

  python check.py            checks that the files cover every k, and every factor (about a minute)
  python check.py --fermat   also repeats the Fermat test for every f = 0 line (base 2; base 5 when x = y) (many core-hours; needs gmpy2)
"""
import sys, math
from multiprocessing import Pool

def phis(n):
    p = list(range(n + 1))
    for i in range(2, n + 1):
        if p[i] == i:
            for j in range(i, n + 1, i): p[j] -= p[j] // i
    return p

def isprime(m):
    if m < 2: return False
    i = 2
    while i * i <= m:
        if m % i == 0: return False
        i += 1
    return True

def fermat(t):
    import gmpy2
    x, y = t
    v = gmpy2.mpz(8) ** x + gmpy2.mpz(8) ** y - 1
    b = 5 if x == y else 2     # x = y gives the Mersenne number 2^(3x+1) - 1, which passes every base-2 test
    return gmpy2.powmod(b, v - 1, v) != 1

if __name__ == "__main__":
    for n in (35408, 39280):
        ph = phis(n)
        want = {(ph[k], ph[n - k] // 2) for k in range(3, n - 2)}
        got = {}
        for line in open(f"n{n}.txt"):
            x, y, f = map(int, line.split()); got[(x, y)] = f
        assert set(got) == want, "the file does not list exactly the pairs that occur"
        nf = na = 0; rest = []
        for (x, y), f in got.items():
            if f > 1:
                assert isprime(f) and (pow(8, x, f) + pow(8, y, f) - 1) % f == 0
                assert max(x, y) > 20          # so the number is larger than its factor f < 2^20
                nf += 1
            elif f == -1:
                g = math.gcd(x, y); t = 8 ** g; m = t * t - t + 1
                assert {(x // g) % 6, (y // g) % 6} == {1, 5} and max(x, y) // g > 5
                assert (pow(t, x // g, m) + pow(t, y // g, m) - 1) % m == 0
                na += 1
            else:
                assert f == 0; rest.append((x, y))
        print(f"n = {n}: {n - 5} values of k, {len(want)} distinct numbers; "
              f"{nf} have a checked prime factor, {na} a checked algebraic factor, {len(rest)} are Fermat-composite")
        if "--fermat" in sys.argv:
            with Pool() as pool:
                assert all(pool.imap_unordered(fermat, rest, chunksize=4))
            print(f"n = {n}: all {len(rest)} Fermat tests repeated, all composite")
