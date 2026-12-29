"""Finite checks for One ramified prime. Run Python 3.8+ with assertions on."""

from itertools import combinations, permutations, product
from math import isqrt, prod


# Each row consists of three alpha coefficients, three distinguished
# theta residues, and D. The residues are taken modulo the respective norms.
CURVES = (
    (((1345, -168, -504), (673, 0, -168), (14617, 57120, 226464)),
     (4008260, 33189068, 3536313104310961), 1297),
    (((505, 840, 336), (1345, -336, -504), (312313, 155568, 168)),
     (23406292, 35822713, 453915494395373), 1801),
)
CERTIFICATES = {
    9649260851338249: (39, (2, 2, 2, 3, 7, 113, 131, 181, 239, 257, 349)),
    4006702251211969: (19, (2, 2, 2, 2, 2, 2, 3, 3, 7, 11, 71, 89, 137, 241, 433)),
}


def prime(n):
    if n in CERTIFICATES:
        # A residue of order n-1 forces the unit group to have size n-1.
        a, factors = CERTIFICATES[n]
        assert prod(factors) == n-1 and all(prime(p) for p in factors)
        return (pow(a, n-1, n) == 1 and
                all(pow(a, (n-1)//p, n) != 1 for p in set(factors)))
    return n > 1 and all(n % d for d in range(2, isqrt(n)+1))


def mul(x, y):
    z = [0]*5
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            z[i+j] += a*b
    for k in (4, 3):
        z[k-3] += z[k]
        z[k-2] += 2*z[k]
        z[k-1] -= z[k]
    return tuple(z[:3])


def norm(x):
    # Determinant in the basis 1, theta, theta^2.
    a, b, c = [mul(x, e) for e in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3] - b[(i+2)%3]*c[(i+1)%3])
               for i in range(3))


def trace(x):
    a, b, c = x
    return 3*a-b+5*c


def f(u):
    return u**3+u**2-2*u-1


def at(x, t, w):
    return (x[0]+x[1]*t+x[2]*t*t) % w


def reduce(x, w):
    return tuple(a % w for a in x)


def dyadic():
    u = (-2, 0, 1)
    assert norm(u) == 1
    assert [27*f(j) % 8 for j in range(8)] == [5, 5, 5, 7, 5, 1, 5, 3]
    squares = [reduce(mul(x, x), 4) for x in product(range(2), repeat=3)]
    assert ["".join(map(str, s)) for s in squares] == [
        "000", "333", "001", "132", "100", "031", "121", "210"]
    assert reduce(mul(u, (15, -3, 0)), 4) == (3, 0, 2)
    assert reduce(u, 4) == (2, 0, 1)
    assert (3, 0, 2) not in squares and (2, 0, 1) not in squares


def curve(alphas, distinguished, D):
    W = tuple(norm(x) for x in alphas)
    assert len(set(W + (D, 2, 3, 7))) == 7 and all(prime(w) for w in W+(D,))
    assert D % 24 == 1 and D % 7 == 2
    for x in alphas:
        assert reduce(x, 168) == (1, 0, 0)
        # All three elementary symmetric functions of conjugates are
        # positive. The characteristic cubic has no nonpositive real root.
        assert trace(x) > 0 and trace(x)**2 > trace(mul(x, x)) and norm(x) > 0
    A, B, C = mul(mul(alphas[0], alphas[1]), alphas[2])
    assert C == 0 and (A % 168, B % 168) == (1, 0)
    assert norm((A, B, C)) == prod(W)
    t = (0, A-B, -B)
    assert reduce(tuple(D*x for x in t), 8) == (0, 1, 0)
    for i, (w, h) in enumerate(zip(W, distinguished)):
        a = (h*h-2) % w
        b = (a*a-2) % w
        assert len({h, a, b}) == 3 and all(f(u) % w == 0 for u in (h, a, b))
        assert at(alphas[i], h, w) == 0 and (A+B*h) % w == 0 and B % w != 0
        for x in alphas:
            # delta_j evaluated at the distinguished place over w_i.
            residue = at(x, a, w)*at(x, b, w) % w
            assert pow(residue, (w-1)//2, w) == 1
        roots = [3*D*at(t, u, w) % w for u in (h, a, b)]
        assert roots[1] == roots[2] != roots[0]
        assert pow(roots[1]-roots[0], (w-1)//2, w) == w-1
    print("Cubic, local symbols and nodal signs passed for", (A, B, D), W)
    return set(W+(D,))


def forms():
    V = [v for v in product(range(2), repeat=3) if sum(v) % 2 == 0]
    for rows in permutations(V[1:]):
        for y in V:
            dy = tuple(sum(b[i]*sum(t*u for t, u in zip(b, y)) for b in rows) % 2
                       for i in range(3))
            assert dy == y
    for a, b, spin in product(range(2), repeat=3):
        other = spin ^ (a == b)
        assert ((1-other == a) + (1-spin == b)) == 1


I = (1, 0, 0, 1)


def add(x, y, m=2):
    return tuple((u+v) % m for u, v in zip(x, y))


def near(x, r, m):
    return add(I, tuple(r*a for a in x), m)


def mat(x, y, m=2):
    a, b, c, d = x
    e, f0, g, h = y
    return reduce((a*e+b*g, a*f0+b*h, c*e+d*g, c*f0+d*h), m)


def inv(x, m):
    a, b, c, d = x
    assert (a*d-b*c) % m == 1
    return reduce((d, -b, -c, a), m)


def lifting():
    F = list(product(range(2), repeat=4))
    sl = {x for x in F if x[0] == x[3]}
    N = [x for x in sl if any(x) and not any(mat(x, x))]
    assert len(N) == 3
    lifts = {}
    for x in N:
        lifts[x] = []
        for y in F:
            a, b, c, d = L = near(add(x, tuple(2*u for u in y), 4), 2, 8)
            if (a*d-b*c) % 8 == 1:
                lifts[x].append(L)
        assert len(lifts[x]) == 8
    coeff = set()
    checks = 0
    for x, y in combinations(N, 2):
        M = add(x, y)
        C = add(M, mat(M, M))
        coeff.add(C)
        for X, Y in product(lifts[x], lifts[y]):
            Z = mat(X, inv(Y, 8), 8)
            assert mat(Z, Z, 8) == near(C, 4, 8)
            comm = mat(mat(X, Y, 8), mat(inv(X, 8), inv(Y, 8), 8), 8)
            assert comm == near(I, 4, 8)
            checks += 1
    span = {(0, 0, 0, 0)}
    for C in coeff | {I}:
        span |= {add(C, v) for v in span}
    assert span == sl and len(sl) == 8
    print("All", checks, "pairs of determinant-one lifts modulo 8 passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions by running Python without -O.")
    dyadic()
    first, second = [curve(*row) for row in CURVES]
    assert first.isdisjoint(second)
    forms()
    lifting()
    print("The two sets are disjoint. Dyadic residues and paired alternatives passed.")


    # Relative Chebotarev law after imposing the common splitting conditions.
    # Label V by 0,1,2,3, with addition given by xor.
    triples = [(u, v, u ^ v) for u in range(4) for v in range(4)]
    bits = [int(len(set(t)) == 3 and 0 not in t) for t in triples]
    assert len(bits) == 16 and sum(bits) == 6
    for t, bit in zip(triples, bits):
        for y in range(4):
            z = 0
            for u in t:
                if u != 0 and y != 0 and y != u:
                    z ^= u
            assert z == y * bit
    assert sum(x != y for x in bits for y in bits) == 120
    print("Relative dimension differences on ordered pairs of triples: 120/256 = 15/32.")

