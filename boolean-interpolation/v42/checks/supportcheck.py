"""Finite rank tests for translation, erasure envelopes and the sign comparison."""
from itertools import combinations_with_replacement
from fractions import Fraction as F


def make_ranks(n, degree):
    N = 1 << n
    rows = [sum(1 << a for a in range(N) if x & a == a
                and a.bit_count() <= degree) for x in range(N)]
    out = []
    for mask in range(1 << N):
        pivots = {}
        for x, row in enumerate(rows):
            if not (mask >> x & 1):
                continue
            while row:
                k = row.bit_length()
                if k not in pivots:
                    pivots[k] = row
                    break
                row ^= pivots[k]
        out.append(len(pivots))
    return out


def parts(mask):
    y = mask
    while True:
        yield y
        if y == 0:
            break
        y = (y - 1) & mask


def check(n):
    N = 1 << n
    universe = (1 << N)-1
    masks = range(universe+1)
    shifts = [[sum(1 << (x ^ z) for x in range(N) if m >> x & 1)
               for z in range(N)] for m in masks]
    total = envelopes = short = 0
    ranks = [make_ranks(n,k) for k in range(-1,n+1)]
    for r, dual in zip(ranks, reversed(ranks)):
        for T in masks:
            A = universe ^ T
            assert r[universe]-r[A] == T.bit_count()-dual[T]
            for J in parts(T):
                assert r[A | J]-r[A] == J.bit_count()-dual[T]+dual[T^J]
                short += 1
            for u in (F(1,3), F(1,2), F(2,3)):
                avg = sum(r[J]*u**J.bit_count()*(1-u)**(T^J).bit_count()
                          for J in parts(T))
                envelope = min(r[J]+u*(T^J).bit_count() for J in parts(T))
                score = max(u*J.bit_count()-r[J] for J in parts(T))
                assert avg <= envelope == u*T.bit_count()-score
                envelopes += 1
            for D in masks:
                loss = r[D]+r[universe ^ D]-r[universe]
                assert 0 <= r[T & D]+r[T & ~D]-r[T] <= loss
                diff = sum(r[T & d] for d in shifts[D])-D.bit_count()*r[T]
                assert 0 <= diff <= N * loss
                total += 1
    print(n, "bits:", total, "splits and translations,", envelopes,
          "erasure comparisons,", short, "dual restrictions")


def signs():
    count = 0
    for steps in range(2,14,2):
        for w in combinations_with_replacement(range(6),steps):
            b = sum(w[steps//2:])-sum(w[:steps//2])
            v = steps*sum(i*i for i in w)-sum(w)**2
            a2 = steps*(max(w)-min(w))
            assert 0 <= 2*b <= a2
            assert (a2-2*b)**2 <= a2**2-4*v
            count += 1
    print(count, "one-variable sign inequalities")


if __name__ == '__main__':
    for n in (1,2,3):
        check(n)
    signs()
