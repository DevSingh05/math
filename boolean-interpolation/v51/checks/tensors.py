"""Finite checks for binary alternating tensor powers and independent blocks."""
from fractions import Fraction
from itertools import product
from math import comb, isqrt
from random import Random


def rank(rows):
    basis = {}
    for row in rows:
        while row:
            p = row.bit_length()
            if p not in basis:
                basis[p] = row
                break
            row ^= basis[p]
    return len(basis)


def submat(rows, target, source):
    return tuple(sum(((rows[i] >> c) & 1) << j for j, c in enumerate(source))
                 for i in target)


def xor(rows, other):
    return tuple(x ^ y for x, y in zip(rows, other))


def space(gens):
    matrices = [(0,) * len(gens[0])]
    for g in gens:
        matrices += [xor(m, g) for m in matrices]
    assert len(set(matrices)) == len(matrices)
    return matrices


def tensor(a, b):
    n = len(b)
    return tuple(sum(y << (n * j) for j in range(len(a)) if x >> j & 1)
                 for x in a for y in b)


def array_rank(blocks, m, n):
    s = len(blocks[0])
    return rank(sum(blocks[i * n + j][r] << (j * s) for j in range(n))
                for i in range(m) for r in range(s))


x, y, z = (0, 4, 2), (2, 1, 0), (4, 0, 1)
alternating = space([x, y, z])
paired = [tensor(x, x)] + [tensor(a, b) for a, b in product((y, z), repeat=2)]
large, left, right = (0, 4, 5, 7, 8), (1, 2), (3, 6)
for block in space(paired):
    for rows, allowed in ((large, large), (left, right), (right, left)):
        assert all(block[i] & ~sum(1 << j for j in allowed) == 0 for i in rows)
    assert rank(block) == (rank(submat(block, large, large))
                           + rank(submat(block, left, right))
                           + rank(submat(block, right, left)))
    assert rank(block) % 2 == 0
for rows, cols in ((left, right), (right, left)):
    assert len({submat(block, rows, cols) for block in space(paired)}) == 16
star = [submat(block, large, large) for block in paired]
assert star[0] == (0, 16, 8, 4, 2)
for j in range(1, 5):
    assert star[j] == (1 << j,) + tuple(int(i == j) for i in range(1, 5))
assert array_rank([star[0], star[1], star[4], star[0]], 2, 2) == 10
print('32 paired matrices, both mixed images and rank-10 array checked')

# Check every shifted compression for 1024 randomly chosen source, target and shift data.
rng = Random(349010)
matrices = space(star)
for _ in range(1024):
    rows = [rng.randrange(32) for _ in range(rng.randrange(6))]
    cols = [rng.randrange(32) for _ in range(rng.randrange(6))]
    shift = [rng.randrange(1 << len(cols)) for _ in rows]
    total = 0
    for block in matrices:
        def apply(v):
            return sum(((r & v).bit_count() % 2) << i for i, r in enumerate(block))
        vectors = [apply(v) for v in cols]
        result = [sum(((r & v).bit_count() % 2) << j for j, v in enumerate(vectors))
                  for r in rows]
        total += rank(xor(result, shift))
    assert 4 * total >= len(matrices) * (rank(rows) + rank(cols) - 5)
print('1024 shifted compressions checked with all 32 blocks per compression')

# Compute every mean in a small grid, including the two boundary axes.
f = {}
for m, n in product(range(3), repeat=2):
    f[m, n] = (Fraction(sum(array_rank(a, m, n) for a in
                           product(alternating, repeat=m*n)), 8 ** (m*n))
               if m * n else 0)
for m, n in product(range(2), repeat=2):
    diff = f[m+1, n+1] - f[m, n+1] - f[m+1, n] + f[m, n]
    assert diff >= 0
    assert 3 - f[m+1, n+1] + f[m, n] <= 3 * diff
for d in range(1, 3):
    for length in range(1, d + 1):
        assert 3*d - f[d, d] <= Fraction(3*(length-1), 2) + Fraction(9*d, length)
for b in range(1, 33):
    assert sum(comb(b, g) * 4**g * 5**(b-g) for g in range(b+1)) == 9**b
for d in range(1, 8193):
    length = isqrt(d-1) + 1
    assert ((length-1)*length + 6*d)**2 <= 49*d*length**2
print('4096 alternating block arrays and all four mixed differences checked')
