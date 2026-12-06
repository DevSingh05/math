# MathOverflow 59634: numerical check of  K_rho >= tau^(-1/2) >= prod_{j<r} (2 n_j)^(-1/2).
# For every set partition rho of [n], n <= NMAX, it builds the multigraph G_rho (blocks are
# vertices, variable x_j is an edge from block(j) to block(j+1), indices mod n), counts its
# spanning trees tau by the matrix-tree theorem, and estimates K_rho by Monte Carlo: sample
# the free variables uniformly in the unit cube and test whether the tree variables land in
# [0,1].  It also prints the exact K for rho = {odds, evens} against the bound as stated in
# the MathOverflow post.
# Usage: python3 check.py [NMAX=7] [SAMPLES=200000]     (needs numpy; about a minute)
import sys, math
from fractions import Fraction
import numpy as np

rng = np.random.default_rng(1)

def partitions(n):
    def rec(i, blocks):
        if i == n:
            yield [b[:] for b in blocks]; return
        for b in blocks:
            b.append(i); yield from rec(i + 1, blocks); b.pop()
        blocks.append([i]); yield from rec(i + 1, blocks); blocks.pop()
    yield from rec(0, [])

def graph(P, n):
    blk = {j: i for i, b in enumerate(P) for j in b}
    return [(blk[j], blk[(j + 1) % n]) for j in range(n)]

def tau(edges, k):
    L = np.zeros((k, k))
    for u, v in edges:
        if u != v: L[u, u] += 1; L[v, v] += 1; L[u, v] -= 1; L[v, u] -= 1
    return round(np.linalg.det(L[1:, 1:])) if k > 1 else 1

def K_monte_carlo(edges, k, N):
    n = len(edges); par = list(range(k))
    def find(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    tree = []
    for i, (u, v) in enumerate(edges):
        if find(u) != find(v): par[find(u)] = find(v); tree.append(i)
    free = [i for i in range(n) if i not in tree]
    B = np.zeros((k, n))
    for i, (u, v) in enumerate(edges):
        if u != v: B[u, i] -= 1; B[v, i] += 1
    M = -np.linalg.solve(B[1:, tree], B[1:, free])      # x_tree = M x_free, integer matrix
    assert np.allclose(M, np.round(M))
    Y = rng.random((N, len(free))) @ M.T
    p = np.all((Y >= 0) & (Y <= 1), axis=1).mean()
    return p, math.sqrt(p * (1 - p) / N)

def central_density(m):   # density at 0 of a sum of m uniforms on [-1/2, 1/2], exact
    s = sum((-1) ** j * math.comb(m, j) * Fraction(m - 2 * j, 2) ** (m - 1) for j in range(m // 2 + 1))
    return s / math.factorial(m - 1)

if __name__ == "__main__":
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 200000
    print("rho = {odds, evens}: exact K, bound in the MO post, our bound 1/sqrt(n)")
    for n in (4, 6, 8, 10):
        K = central_density(n)
        print(f"  n={n}: K = {K} = {float(K):.4f}   MO bound {math.sqrt(6 / (math.pi * n)):.4f}   ours {n ** -0.5:.4f}")
    bad = 0; tightest = (9, None)
    for n in range(2, nmax + 1):
        seen = set(); count = 0
        for P in partitions(n):
            k = len(P)
            if k == 1: continue
            e = graph(P, n)
            key = (tuple(sorted(tuple(sorted(x)) for x in e if x[0] != x[1])), tuple(len(b) for b in P))
            if key in seen: continue
            seen.add(key); count += 1
            K, se = K_monte_carlo(e, k, N); t = tau(e, k)
            sizes = sorted(len(b) for b in P)
            b1 = t ** -0.5; b2 = math.prod((2 * s) ** -0.5 for s in sizes[:-1])
            b3 = ((k - 1) / (2 * n)) ** ((k - 1) / 2)
            assert b3 <= b2 + 1e-12 <= b1 + 2e-12
            if K < b1 - 4 * se: bad += 1; print("VIOLATION", n, P, K, b1)
            if K / b1 < tightest[0]: tightest = (K / b1, P)
        print(f"n={n}: {count} graphs checked")
    print(f"violations of K >= tau^(-1/2): {bad};  smallest K*sqrt(tau) seen: {tightest[0]:.3f} at {tightest[1]}")
