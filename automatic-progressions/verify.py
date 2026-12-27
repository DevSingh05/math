#!/usr/bin/env python3
"""Exact, finite verification for the six-letter substitution.
No guessed formula or upper bound is used to compute each maximum.
Python 3.9+, standard library. Usage: python3 verify.py [max_n].
"""
import sys

sigma = dict(zip("abcdef", ("ad", "bc", "ea", "ab", "bf", "ba")))

def legal_pairs(seed):
    # Compute the closure of the letters and adjacent pairs in successive
    # iterates. Prolongability makes the sets increasing.
    letters, pairs = {seed}, set()
    while True:
        new_letters = set("".join(sigma[x] for x in letters))
        new_pairs = {sigma[x] for x in letters} | {
            sigma[x][-1] + sigma[y][0] for x, y in pairs}
        if (new_letters, new_pairs) == (letters, pairs):
            return pairs
        letters, pairs = new_letters, new_pairs

pairs = legal_pairs("a")
assert pairs == legal_pairs("b")

# Summary of a word sampled in a single residue class:
# length, first, last, equal-prefix length, equal-suffix length, best run
empty = (0, "", "", 0, 0, 0)

def merge(A, B):
    if not A[0]:
        return B
    if not B[0]:
        return A
    n, x, y, left, right, m = A
    k, z, w, pre, suf, p = B
    join = y == z
    return (n+k, x, w, left + (pre if join and left == n else 0),
            suf + (right if join and suf == k else 0),
            max(m, p, right+pre if join else 0))

def exact(d):
    # T[x][r] summarizes the subsequence of sigma^m(x) with index r mod d.
    size = 1
    T = {x: [(1,x,x,1,1,1)] + [empty]*(d-1) for x in sigma}
    for level in range(100):
        def entries(x, y):
            A, B = T[x], T[y]
            for i in range(d):
                yield merge(A[i], B[(i-size) % d])
        if size >= d:
            best = max(s[5] for x,y in pairs for s in entries(x,y))
            # A progression with best+1 terms spans best*d positions
            # from its first to its last index. It would fit in two
            # consecutive aligned blocks. Every legal pair was inspected.
            if best*d <= size:
                return best, level
        T = {x: list(entries(y,z)) for x,(y,z) in sigma.items()}
        size *= 2
    raise RuntimeError("No finite certificate within level limit")

def letter(index, seed="a"):
    for digit in bin(index)[2:]:
        seed = sigma[seed][int(digit)]
    return seed

def test(max_n):
    print("legal pairs for both seeds:", " ".join(sorted(pairs)))
    print(" n      d      A(d)   block exponent")
    for n in range(max_n+1):
        d = 2**n + 2
        value, level = exact(d)
        print(f"{n:2d} {d:6d} {value:8d} {level:8d}", flush=True)
        if n >= 7:
            assert value == 2**(n-2)+3
            m = n-1
            P = 2**m
            z = 2**(2*(m//2)+2)
            start = 2*(P*z-2*(P+1))
            assert all(letter(start+i*d) == "a" for i in range(value))
    print("All tests passed.")

if __name__ == "__main__":
    test(int(sys.argv[1]) if len(sys.argv) > 1 else 12)

