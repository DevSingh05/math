"""Exact checks for Inertia.md and Trinomials.md. Requires Python 3 and SymPy.

The general test accepts supplied factorizations of absolute discriminants.
It checks the prime factors by deterministic primality tests below 2**64.
A failed sufficient condition does not imply that a polynomial is unfair.
"""
from collections import Counter
from itertools import product

from sympy import Poly, Symbol, ZZ, expand, isprime, rem
from sympy.polys import galoistools as gf

x = Symbol("x")


def capacity(C, factorizations):
    """Return all b_p at primes of the individual squarefree layers."""
    assert C.domain == ZZ and C.LC() == C.nth(0) == 1
    assert set(C.all_coeffs()) <= {0, 1}
    cap = Counter()
    for H, e in C.sqf_list()[1]:
        remaining = abs(int(H.discriminant()))
        assert remaining
        for p, exponent in factorizations.get(e, {}).items():
            assert 1 < p < 2**64 and isprime(p) and exponent > 0
            remaining, residue = divmod(remaining, p**exponent)
            assert residue == 0
            coeffs = [int(a) % p for a in H.all_coeffs()]
            unit, factors = gf.gf_sqf_list(coeffs, p, ZZ)
            recovered = [unit]
            for f, mult in factors:
                assert gf.gf_sqf_p(f, p, ZZ)
                for _ in range(mult):
                    recovered = gf.gf_mul(recovered, f, p, ZZ)
                cap[p] += e*(len(f)-1)*(mult//2)
            assert recovered == coeffs
        assert remaining == 1
    return dict(cap)


def examples():
    C = Poly((1+x+x**12)*(1+x**13+x**19), x)
    factors = {3:2, 5:1, 67:1, 89:1, 877:1, 1123:1, 6521:2,
               19395030961:1, 98663:1, 303887650217:1}
    assert max(factors.values()) == 2
    caps = capacity(C, {1:factors})
    assert all(c <= 2 for c in caps.values())
    print("Degree 31 finite-prime capacities:", sorted(caps.items()))

    # Repeated root example. The coprime trinomial derivative argument
    # handles all primes without factoring a large discriminant.
    A = 1+x**7+x**27
    H = 1-x+x**2
    C = Poly((1+x)*(1+x**3)*A, x)
    assert set(C.all_coeffs()) == {0,1}
    assert C.sqf_list() == (1, [(Poly(H*A,x),1), (Poly(1+x,x),2)])
    assert rem(A,H,x) == x

    # The repeated-root count must see multiplicity layers separately.
    B = Poly((1+x)*(1+x**3),x)
    assert capacity(B, {1:{3:1}}) == {3:1}

    # Two standard representations of dimension 8 occur.
    T1 = 1+x+x**9
    T2 = 1+x**4+x**11
    cyclo = 1+x+x**2
    U = Poly(T1,x)
    V = Poly(T2,x).exquo(Poly(cyclo,x))
    assert U.degree() == V.degree() == 9
    assert U.is_irreducible and V.is_irreducible
    assert U.eval(1) == 3 and V.eval(1) == abs(V.eval(-1)) == 1
    sums = [i+j for i,j in product((0,1,9),(0,4,11))]
    assert len(set(sums)) == 9 and (min(sums),max(sums)) == (0,20)

    # The two doubled base trinomials of Double.md.
    examples = [(1,7), (9,19)]
    C = 1+x
    for i,j in examples:
        T = Poly(1+x**i+x**j,x)
        assert T.is_irreducible and T.set_modulus(2).is_sqf
        C *= T.as_expr().subs(x,x**2)
    assert set(Poly(C,x).all_coeffs()) == {0,1}
    for triple in product((0,1), repeat=3):
        rotated = triple[1:]+triple[:1]
        assert sum(a!=b for a,b in zip(triple,rotated)) == (2 if len(set(triple))>1 else 0)
    # A tripled orbit. A nonconstant choice on at least five indices
    # has three indices with exactly two equal entries.
    for triple in product(range(3), repeat=3):
        if len(set(triple)) == 2:
            rotated = triple[1:]+triple[:1]
            assert sum((a-b)%3!=0 for a,b in zip(triple,rotated)) == 2
    for i,j in product((1,2),repeat=2):
        assert (i*j)%3 != 0
    assert Poly(1+x+x**9,x).is_irreducible
    assert set(Poly((1+x)*(1+x**3+x**27),x).all_coeffs()) == {0,1}

    # Symbolic values at a hypothetical repeated root of a primitive trinomial.
    u,v = Symbol("u"),Symbol("v")
    assert expand(-v*u*(u-1)+u*v*(v-1)-u*v*(v-u)) == 0
    print("Layer, repeated-root and two-orbit examples passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    examples()
