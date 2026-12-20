"""Exact finite part of the exponent-nine descent, using only Python integers."""
import re
from itertools import product
from math import isqrt, prod
from pathlib import Path


def forms(u, v):
    return (u**3 - 3*u**2*v - 6*u*v**2 + 17*v**3,
            u**3 + 3*u**2*v - 6*u*v**2 - 17*v**3)


def twists():
    # The pair at 2 indicates whether 2 divides u or v. The four
    # alternatives at 3 track divisibility of u, v, A or B respectively.
    for (u2,v2), (u3,v3,a3,b3), h in product(
            [(2**8,1),(1,2**4)],
            [(3**8,1,1,1),(1,3**4,1,1),(1,1,9,1),(1,1,1,9)],
            [1,17]):
        yield u2*u3*h, v2*v3, h*a3, h*b3


def surviving_pairs(twist, prime):
    powers = {pow(i,9,prime) for i in range(prime)}
    us, vs, left, right = [{c*t % prime for t in powers} for c in twist]
    return [(u,v) for u,v in product(us,vs) if (u or v)
            and forms(u,v)[0] % prime in left and forms(u,v)[1] % prime in right]


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    cases = set(twists())
    assert len(cases) == 16
    for p in [19, 109]:
        assert all(p % d for d in range(2,p) if d*d <= p)
        cases = {t for t in cases if surviving_pairs(t,p)}
        print(f"After reduction modulo {p}: {len(cases)} cases")
    last = (17*6**8, 1, 17, 17)
    assert cases == {(1,6**4,1,1),last}
    # Projectivize: when v is a unit, divide by v, v^3 respectively.
    # In the last case v is itself a ninth power, so no coset changes.
    forced = []
    for p in range(19, 10001, 18):
        if any(p % d == 0 for d in range(2,isqrt(p)+1)):
            continue
        powers = {pow(i,9,p) for i in range(1,p)}
        scaled = {17*t % p for t in powers} | {0}
        def passes(u,v):
            return all(z % p in scaled for z in forms(u,v))
        if passes(last[0],0):
            continue
        if any(passes(last[0]*t % p,1) for t in powers):
            continue
        assert passes(0,1)
        if p <= 500:
            assert all(u == 0 for u,v in surviving_pairs(last,p))
        forced.append(p)
    root = 6*prod(forced)
    assert len(forced) == 31 and len(str(root**2)) == 180
    note = Path(__file__).with_name("STATUS.md").read_text()
    entries = note.split("The 31 primes so obtained are")[1].split("gathered}")[1]
    assert list(map(int,re.findall(r"[0-9]+",entries))) == forced
    print("Forced prime factors:", forced)
    print("Number of forced auxiliary primes:", len(forced))
    print("Denominator is a multiple of the square of", root)
    print("Digits of the square:",len(str(root*root)))


if __name__ == '__main__':
    main()
