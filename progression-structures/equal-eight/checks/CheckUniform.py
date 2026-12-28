"""Check the two supplied lists by exact arithmetic.

Run python3 CheckUniform.py DIRECTORY. DIRECTORY must contain both input
files, whose sorted-line SHA-256 hashes are checked before enumeration. This
script verifies exclusions for those lists. It does not generate them.
"""
import sys
import hashlib
from pathlib import Path
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import gcd

hashes = {'orbits-10 16': 'da9b5eb2610ed36cd21a8e08ff901eb983d40d480c6edcee5e23306027ffd6ee', 'orbits-6 -16': 'cbb22e4124822b0a886119c05ab225b14c34b7b7dab2d708df101bd47fa7d1ba'}
def read():
    """Relabel the unique count row as zero and the equal rows as one and two."""
    for filename, expected in hashes.items():
        data = (Path(sys.argv[1]) / filename).read_bytes()
        assert hashlib.sha256(b''.join(sorted(data.splitlines(keepends=True)))).hexdigest() == expected
        for line in data.decode().splitlines():
            fields = line.split()
            ww = fields[:3]
            M = tuple(tuple(w.count(str(i)) for i in range(3)) for w in ww)
            i = next(i for i in range(3) if M.count(M[i]) == 1)
            ids = [i] + [j for j in range(3) if j != i]
            A,B,C = [''.join(str(ids.index(int(x))) for x in ww[j]) for j in ids]
            z0,z1,z2 = [int(fields[3+j]) for j in ids]
            assert z1 == z2
            assert len(set((A,B,C))) == 3
            yield A,B,C,z0,z1

def typ(A,B,C):
    if all((x == '0') == (y == '0') for x,y in zip(B,C)):
        return 'parallel'


def L(s, t):
    return next((i for i in range(len(s)) if s[i] != t[i]), 8)


def ang(w):
    """Classify the first letter map and the stable parity test."""
    f = tuple((int(a[0]) for a in w))

    def it(i):
        for _ in range(6):
            i = f[i]
        return i
    c = tuple((it(i) for i in range(3)))
    if len(set(c)) == 3:
        return 'perm'
    if len(set(c)) == 1:
        return 'coalesce'
    t = tuple((i for i in range(3) if c.count(c[i]) == 2))
    k = L(w[t[0]], w[t[1]])
    if set((int(w[i][k]) for i in t)) == set(t):
        return 'recurse'
    A, B = (w[0].count('0'), w[1].count('0'))
    x, y = (8 - A, -B)
    g = gcd(x, y)
    x //= g
    y //= g
    s = sum((x if h == '0' else y for h in w[t[0]][:k]))
    return 'odd' if s % 2 else 'even'


def rotate(w):
    while len(set((i[0] for i in w))) == 1:
        w = tuple((i[1:] + i[0] for i in w))
    return w


def cls(w, a, b):
    """Determine whether parity or the rational gap excludes the rule."""
    w = rotate(w)
    r = ang(w)
    if r == 'odd' or r == 'perm':
        return r
    if r == 'even':
        return 'even'
    t = tuple((i for i in range(3) if tuple((i[0] for i in w)).count(w[i][0]) == 2))
    k = L(w[t[0]], w[t[1]])
    u = w[t[0]][:k].count('0')
    A, B = (w[0].count('0'), w[1].count('0'))
    x, y = (8 - A, -B)
    g = gcd(x, y)
    x //= g
    y //= g
    s = u * x + (k - u) * y
    same = set((int(w[i][k]) for i in t)) == set(t)
    if r == 'coalesce' and same:
        return 'odd2' if s % 2 else 'even'
    q = 1 if r == 'recurse' else -1
    beta = A - B
    for _ in range(20):
        a, b = (A * a + (8 - A) * b, B * a + (8 - B) * b)
        g = gcd(a, b)
        a //= g
        b //= g
    z = F(a - b, x - y)
    c = a - x * z
    r = F(k, 8 - q) * c + F(s, beta - q) * z
    return ('div+' if q == 1 else 'div-') if r.denominator > 1 else 'open'


O = (0, 0)


def plus(x, y):
    return (x[0] + y[0], x[1] + y[1])


def scale(c, x):
    return (c * x[0], c * x[1])


def pref(w, a, b):
    return plus(scale(w.count('0'), a), scale(len(w) - w.count('0'), b))


def advance(w, a, b):
    return (pref(w[0], a, b), pref(w[1], a, b))


def diff(q, p):
    r = Counter(q)
    r.subtract(p)
    return {k: v for k, v in r.items() if v}


def minus(u, q):
    return diff(q, {plus(k, u): v for k, v in q.items()})


def step(w, a, b, i, j, l, N, D, key):
    """Apply the matrix to a numerator and denominator and compute the determinant order."""
    R = [[[] for _ in range(3)] for _ in range(3)]
    for r, row in enumerate(w):
        for t, c in enumerate(row):
            R[r][int(c)].append(pref(row[:t], a, b))
    det = Counter()
    for p, q, r in permutations(range(3)):
        for x, y, z in product(R[0][p], R[1][q], R[2][r]):
            det[plus(x, plus(y, z))] += (q - p) * (r - p) * (r - q) // 2
    d = min((k for k, v in det.items() if v), key=key)
    pp = []
    for row in R:
        u = Counter()
        for c, src in [(j, N), (l, D)]:
            for h in row[c]:
                for k, v in src.items():
                    u[plus(k, h)] += v
        pp.append(u)
    lengths = list(map(lambda x: pref(x, a, b), w))

    def entry(r):
        return diff(minus(lengths[i], pp[r]), minus(lengths[r], pp[i]))
    return (entry(j), entry(l), d)


def germ(w, A0, B0, pm, sgn, maxj=2):
    """For a chosen leading sign and length ordering, return the depth of failure if seen."""
    w = rotate(w)
    label = cls(w, A0, B0)
    if label not in ('even', 'open'):
        return 0
    if label == 'open':
        return None
    f = tuple((int(r[0]) for r in w))
    i, j = tuple((k for k in range(3) if f.count(f[k]) == 2))
    l = 3 - i - j
    k = L(w[i], w[j])
    A, B = (w[0].count('0'), w[1].count('0'))
    x, y = (8 - A, -B)
    g = gcd(x, y)
    x //= g
    y //= g
    key = lambda u: (sum(u), sgn * u[0])
    a, b = ((1, 0), (0, 1))
    z = pref(w[i][:k], a, b)
    N, D = ({z: pm}, {O: 1})
    t = z
    ordD = O
    for J in range(1, maxj + 1):
        a, b = advance(w, a, b)
        N, D, d = step(w, a, b, i, j, l, N, D, key)
        o = min(D, key=key)
        change = plus(o, scale(-1, ordD))
        assert key(t) >= key(change)
        t = plus(plus(t, d), scale(-2, change))
        bound = plus(t, scale(2, o))
        ordD = o
        mod = 2 ** (J + 1)
        phi = lambda p: ((p[0] - o[0]) * x + (p[1] - o[1]) * y) % mod == 0
        assert phi(min(N, key=key))
        keep = lambda r: {p: v for p, v in r.items() if key(plus(p, o)) <= key(bound)}
        n1, d1 = (keep(N), keep(D))
        c = Counter()
        for aa, bb, m in [(n1, d1, 1), (d1, n1, -1)]:
            for p, v in aa.items():
                if phi(p):
                    continue
                for q, u in bb.items():
                    if not phi(q):
                        continue
                    h = plus(p, q)
                    if key(h) <= key(bound):
                        c[h] += m * v * u
        if any(c.values()):
            return J
    return None


def fail(w, a, b, m):
    """Require failure for both leading signs in an available length ordering."""
    outcomes = []
    for s in (-1, 1):
        beta = w[0].count('0') - w[1].count('0')
        sigma = (a - b) * (w[1].count('0') * a + (8 - w[0].count('0')) * b)
        assert beta in (2, -2) and sigma != 0
        if beta > 0 and s * sigma < 0:
            continue
        r = [germ(w, a, b, t, s, m) for t in (-1, 1)]
        if all((h is not None for h in r)):
            outcomes.append(max(r))
    return min(outcomes, default=None)


def terminal(w):
    """Recognize the four rows with perpetual coefficient propagation."""
    w = rotate(w)
    table = {('21001000','21002102','02121002'), ('10100002', '01210202', '10202201'), ('02110020', '11022210', '02121210'), ('01220010', '01212120', '22011120')}
    return w in table


def run():
    counts = Counter()
    for A, B, C, a, b in read():
        w = (A, B, C)
        assert all((len(r) == 8 for r in w))
        assert sorted(B) == sorted(C)
        assert abs(A.count('0') - B.count('0')) == 2
        if typ(*w) == 'parallel':
            counts['scalar'] += 1
            continue
        v = tuple((i[::-1] for i in w))
        x, y = (cls(w, a, b), cls(v, a, b))
        reason = next((z for z in ('perm', 'odd', 'odd2', 'div+', 'div-') if z in (x, y)), None)
        if reason:
            counts[reason] += 1
            continue
        depth = fail(w, a, b, 2) or fail(v, a, b, 2)
        if depth:
            counts['germ ' + str(depth)] += 1
            continue
        assert terminal(w) or terminal(v), (w, a, b)
        counts['propagation'] += 1
    print(sorted(counts.items()), sum(counts.values()))


if __name__=='__main__':
    if len(sys.argv) != 2 or not __debug__:
        raise SystemExit("Use python3 CheckUniform.py DIRECTORY with assertions enabled.")
    run()
