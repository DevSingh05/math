"""Finite checks for the doubling step and its separate pools."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb

# Each live slot has three low states and three high states.
# A high state is indexed by the complementary low color.
def rank(n, terms):
    pivots = {}
    for states in product(range(6), repeat=n):
        if sum(x < 3 for x in states) < 2 * len(terms):
            continue
        vec = {states}
        for edges in terms:
            nxt = set()
            for v in vec:
                for i, j in edges:
                    a, b = v[i], v[j]
                    if a >= 3 or b >= 3:
                        continue
                    # Sum the three equal-color tensors on this edge.
                    for c in range(3):
                        if c == a or c == b:
                            continue
                        w = list(v)
                        w[i], w[j] = 6-a-c, 6-b-c
                        nxt.symmetric_difference_update([tuple(w)])
            vec = nxt
        bits = sum(1 << sum(x * 6**i for i, x in enumerate(v)) for v in vec)
        while bits:
            pos = bits.bit_length()
            if pos not in pivots:
                pivots[pos] = bits
                break
            bits ^= pivots[pos]
    return len(pivots)


def experiment():
    assert rank(2, [[(0, 1)]]) == 8
    cases = strict = positive = 0
    # Two batches with three positions. Process 01 before 12.
    # For each initial pattern compare actual rank with the rank
    # after deleting the occurrences consumed by the first edge.
    for mask in range(64):
        surviving = [i for i in range(6) if mask >> i & 1]
        n = len(surviving)
        indices = {x: i for i, x in enumerate(surviving)}
        for r, t in product(range(1, 4), repeat=2):
            actual = [[], []]
            matched = [[], []]
            for offset in [0, 3]:
                used = False
                for j, row in enumerate([r,t]):
                    i = offset + j
                    if i not in indices or i+1 not in indices:
                        continue
                    if row >> (offset//3) & 1:
                        edge = (indices[i], indices[i+1])
                        actual[j].append(edge)
                        if not used:
                            matched[j].append(edge)
                    used = True
            if n < 4 or not all(actual):
                continue
            x = rank(n, actual)
            y = rank(n, matched)
            assert x >= y
            assert y == (8**2 * 6**(n-4) if all(matched) else 0)
            cases += 1
            positive += int(y > 0)
            strict += int(x > y)
    assert strict > 0 and positive > 0
    print(cases, 'overlapping comparisons,', positive, 'positive,', strict, 'strict')


def pair_counts():
    cases = 0
    for h in range(2, 9):
        edges = list(combinations(range(h), 2))
        for shift in range(len(edges)):
            order = edges[shift:] + edges[:shift]
            for mask in range(1 << h):
                active = {i for i in range(h) if mask >> i & 1}
                count = 0
                for i, j in order:
                    if i in active and j in active:
                        active.difference_update([i,j])
                        count += 1
                assert len(active) <= 1 and count == mask.bit_count()//2
                cases += 1
        for b in range(17):
            p = F(b, 16)
            mean = sum(F(i//2, 2)*comb(h,i)*p**i*(1-p)**(h-i) for i in range(h+1))
            assert 4*mean == h*p - (1-(1-2*p)**h)/2
            assert 4*mean >= h*p-1
    print(cases, 'greedy matching patterns and 119 mean counts checked')
    for d in [1, 2, 4, 8, 16, 32]:
        for r in [F(2,3), F(8,9), F(1)]:
            efficiency = 0
            for j in range(1, 11):
                rate = F(1,12*d**(2*j)) + r/(4*d**2)*efficiency/(3*d**(j-1))**2
                efficiency = rate * (3*d**j)**2
                assert efficiency == F(3,4)*sum((r/4)**i for i in range(j))
                assert 0 < efficiency <= 1
    print('180 exact efficiency calculations passed')


if __name__ == '__main__':
    experiment()
    pair_counts()
