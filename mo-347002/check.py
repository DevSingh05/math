# MathOverflow 347002: the alternating sum S_k on the Cayley-Dickson algebra A_n (dimension 2^n),
# in exact integer arithmetic.
#   python3 check.py 5 17      -> S_17(e_1, ..., e_17) in the 32-dimensional algebra (nonzero)
#   python3 check.py 4 17 7    -> S_17 on random integer sedenions, seed 7 (zero)
# Needs numpy (used only for object arrays of Python integers).
import sys, random, itertools
import numpy as np

def conj(a):
    c = [-t for t in a]; c[0] = a[0]; return c
def mul(a, b):
    n = len(a)
    if n == 1: return [a[0]*b[0]]
    h = n//2
    a1, a2, c, d = a[:h], a[h:], b[:h], b[h:]
    p = [s-t for s, t in zip(mul(a1, c), mul(conj(d), a2))]
    q = [s+t for s, t in zip(mul(d, a1), mul(a2, conj(c)))]
    return p+q
def basis(i, N):
    v = [0]*N; v[i] = 1; return v
def Lmat(x, N):
    # matrix of y -> x*y
    M = np.zeros((N, N), dtype=object)
    for j in range(N):
        col = mul(x, basis(j, N))
        for i in range(N): M[i, j] = col[i]
    return M

def alt_dp(Ls, y):
    k = len(Ls)
    g = {0: y}
    for S in range(1, 1 << k):
        acc = None
        pos = 0
        for i in range(k):
            if S >> i & 1:
                t = Ls[i].dot(g[S ^ (1 << i)])
                if pos & 1: t = -t
                acc = t if acc is None else acc + t
                pos += 1
        g[S] = acc
        # free memory of smaller layers is skipped; k<=17 is fine
    return g[(1 << k) - 1]

def alt_brute(xs, y):
    k = len(xs); N = len(y); tot = [0]*N
    for perm in itertools.permutations(range(k)):
        inv = sum(1 for i in range(k) for j in range(i+1, k) if perm[i] > perm[j])
        v = y
        for i in reversed(perm): v = mul(xs[i], v)
        s = -1 if inv & 1 else 1
        tot = [a+s*b for a, b in zip(tot, v)]
    return tot

if __name__ == "__main__":
    n = int(sys.argv[1]); k = int(sys.argv[2]); N = 1 << n
    if len(sys.argv) > 3:
        rng = random.Random(int(sys.argv[3]))
        xs = [[rng.randint(-3, 3) for _ in range(N)] for _ in range(k)]
        y = [rng.randint(-3, 3) for _ in range(N)]
    else:
        xs = [basis(i+1, N) for i in range(k)]; y = basis(0, N)
    if k <= 7:
        b = alt_brute(xs, y)
    Ls = [Lmat(x, N) for x in xs]
    r = alt_dp(Ls, np.array(y, dtype=object))
    if k <= 7: assert list(r) == b, "DP != brute"; print("DP matches brute force")
    print("n=%d k=%d result:" % (n, k), list(r))
    print("ZERO" if all(t == 0 for t in r) else "NONZERO")
