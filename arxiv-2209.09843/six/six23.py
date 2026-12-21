"""Exact certificates for Six23.md. Python 3 with SymPy, no searches over label sets."""

from collections import Counter
from itertools import combinations, product
from math import comb
import sympy as s

a, B, l = s.symbols("a B l")


def unique_lambda():
    P = 2 - 3 * l**2 + 2 * l**4
    D = l * (3 * l**2 + l - 1)
    assert s.resultant(D, P, l) == 226
    tau = -P / D
    g = s.cancel(B**2 - B * tau + tau**2 - tau + 1 - 1 / l**2).as_numer_denom()[0]
    h = s.cancel(l**2 + l * (tau - B) - a).as_numer_denom()[0]
    assert s.degree(g, l) == 8 and s.degree(h, l) == 4
    P0 = s.Poly(s.resultant(g, h, l), a, B).primitive()[1].as_expr()
    R = s.gcd(s.resultant(P0, P0.diff(a), B), s.resultant(P0, P0.diff(B), B))
    H = s.Poly(R, a).sqf_part()
    assert H.degree() == 30 and abs(H.LC()) == 37340352
    assert H.set_modulus(5).is_irreducible
    for u in (1, -1):
        assert s.Poly(g.subs(l, u), B).count_roots(0, 1) == sum(
            g.subs({l: u, B: y}) == 0 for y in (0, 1)
        )
    print("Type I: degree-30 obstruction, irreducible modulo 5, passed.")


def bernstein(f):
    # Integer coefficients of (1+x)^m(1+y)^n f(x/(1+x),y/(1+y)).
    m, n = f.degree(a), f.degree(B)
    h = [[0] * (n + 1) for _ in range(m + 1)]
    for (i, j), c in f.terms():
        for r, k in product(range(i, m + 1), range(j, n + 1)):
            h[r][k] += int(c) * comb(m - i, r - i) * comb(n - j, k - j)
    return h


def transpose(h):
    return list(zip(*h))


def split(h):
    # For y mapped to y/2 replace Y=y/(1-y) by Y/(2+Y),
    # and for (1+y)/2 replace Y by 1+2Y. Clear positive denominators.
    m = len(h[0]) - 1
    left = []
    right = []
    for row in h:
        left.append(
            [
                sum(row[j] * comb(m - j, i - j) for j in range(i + 1)) * 2 ** (m - i)
                for i in range(m + 1)
            ]
        )
        right.append(
            [
                sum(row[j] * comb(j, i) for j in range(i, m + 1)) * 2**i
                for i in range(m + 1)
            ]
        )
    return left, right


def negative_test(polys):
    stats = Counter()
    stack = [(0, [(i, bernstein(f)) for i, f in polys.items()])]
    while stack:
        depth, forms = stack.pop()
        remain = []
        for i, h in forms:
            if max(map(max, h)) <= 0 and min(map(min, h)) < 0:
                stats[i] += 1
                break
            if min(map(min, h)) < 0:
                remain.append((i, h))
        else:
            assert remain and depth < 12
            children = [[] for _ in range(4)]
            for i, h in remain:
                for y, hy in enumerate(split(h)):
                    for x, hx in enumerate(split(transpose(hy))):
                        children[x * 2 + y].append((i, transpose(hx)))
            stack.extend((depth + 1, c) for c in children)
    return stats


def seven():
    # Here a stands for b in the text, B for beta.
    zero = s.Poly(0, a, B, domain=s.ZZ)
    one = s.Poly(1, a, B, domain=s.ZZ)
    H = [one]
    for i in range(1, 27):
        w = zero if i in (1, 2, 4) else one
        for d, k in [(3, B), (5, a), (7, 1)]:
            if i >= d:
                w = w - s.Poly(k, a, B, domain=s.ZZ) * H[i - d]
        H.append(w)
    assert (
        H[3].as_expr() == 1 - B
        and H[5].as_expr() == 1 - a
        and H[6].as_expr() == 1 - B + B**2
    )
    for i in range(14, 27):
        pred = [H[i - j].as_expr() for j in (3, 5, 7) if H[i - j] != zero]
        rr = [s.resultant(u, v, B) for u, v in combinations(pred, 2)]
        G = s.Poly(s.gcd_list(rr), a).sqf_part()
        if i == 14:
            assert G.as_expr() == (
                s.Poly((2 * a - 1) * (8 * a * a - 4 * a + 1), a).as_expr()
            )
        else:
            assert G.degree() == 0
    polys = {i: H[i] for i in (12, 13, 24, 26)}
    polys["mix"] = s.Poly(
        H[24].as_expr()
        + H[26].as_expr()
        + 3 * a * H[10].as_expr()
        + 3 * B * H[12].as_expr(),
        a,
        B,
    )
    stats = negative_test(polys)
    assert sum(stats.values()) == 79
    print("Type II: missing rows excluded, Bernstein boxes:", dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Please run with assertions enabled.")
    unique_lambda()
    seven()
