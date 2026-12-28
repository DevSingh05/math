"""Independent check of the order-3 tower correction with residue degree 3.

Directly evaluate the relevant signed Jacobi sums at d=27 and p^f=p^3,
where Frobenius descent and the power residue correction interact.
Python 3.10+ with SymPy. Memory under 150 MiB at the included examples.
"""
from itertools import product
from math import gcd
from sympy import factorint, isprime


def test(p, expected):
    assert isprime(p) and (p-1) % 9 == 0 and (p-1) % 27
    q = p**3
    # Construct F_(p^3) as F_p[u]/(u^3-c) using a noncube c.
    c = next(c for c in range(2, p) if pow(c, (p-1)//3, p) != 1)
    one = (1, 0, 0)

    def mul(x, y):
        a,b,d = x
        e,f,g = y
        return ((a*e+c*(b*g+d*f)) % p, (a*f+b*e+c*d*g) % p,
                (a*g+b*f+d*e) % p)

    def power(x, k):
        y = one
        while k:
            if k % 2:
                y = mul(x, y)
            x = mul(x, x)
            k //= 2
        return y

    primes = factorint(q-1)
    h = next(x for x in product(range(p), repeat=3) if any(x)
             and all(power(x, (q-1)//r) != one for r in primes))
    # Choose the prime by requiring the abstract zeta_27 to reduce to
    # h^((q-1)/27). Traverse all elements, recording the character values.
    labels = {}
    x = one
    for j in range(q-1):
        labels[x] = j % 27
        x = mul(x, h)
    assert len(labels) == q-1 and x == one

    def signed(a, b):
        v = [0]*27
        for (r,s,t), i in labels.items():
            if (r,s,t) != one:
                j = labels[((1-r)%p, (-s)%p, (-t)%p)]
                v[(a*i+b*j)%27] -= 1
        return v

    def normal(v):
        # Phi_27(X) = X^18 + X^9 + 1.
        return tuple(v[i]-v[18+i%9] for i in range(18))

    def times(v, w):
        out = [0]*27
        for i,x in enumerate(v):
            for j,y in enumerate(w):
                out[(i+j)%27] += x*y
        return normal(out)

    left = signed(1, 10)
    right = signed(11, 19)
    assert left == signed(p, 10*p)
    assert right == signed(11*p, 19*p)
    product_j = times(left, right)
    exponents = [i for i in range(27)
                 if product_j == normal([q*int(j==i) for j in range(27)])]
    assert len(exponents) == 1
    e, = exponents
    assert e == -3*labels[(3,0,0)] % 27
    assert 27//gcd(e,27) == expected
    assert expected == (1 if pow(3,(p-1)//3,p) == 1 else 3)
    print(f"d=27 p={p} f=3 Q={q} u^3={c} h={h} product/Q=zeta_27^{e} order={expected}")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    test(19, 3)
    test(73, 1)
