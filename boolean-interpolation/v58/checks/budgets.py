"""Small rank checks for scalar budgets, and a numerical one-site check."""
from itertools import product
from math import log2

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

def spaces(n):
    found = {frozenset({0})}
    todo = list(found)
    while todo:
        basis = todo.pop()
        for x in range(1, 1 << n):
            if x in basis:
                continue
            z = basis | frozenset(u ^ x for u in basis)
            if z not in found:
                found.add(z)
                todo.append(z)
    return found

def constraints(V, sites):
    ans = []
    for q in product(range(5), repeat=sites):
        rows = [l << (2*i) for i, a in enumerate(q)
                for l in ((1, 2) if a == 4 else (a,) if a else ())]
        image = {tuple((x & r).bit_count() % 2 for r in rows) for x in V}
        rank = len(image).bit_length()-1
        assert 1 << rank == len(image)
        ans.append((q, 8*rank))
    return ans

def slack(table, q, bound):
    return bound - sum(table[i][a] for i, a in enumerate(q))

def increase(table, con, i, a, cap):
    room = min(slack(table, q, bound) for q, bound in con if q[i] == a)
    assert room >= 0
    table[i][a] = min(cap, room + table[i][a])

def check(V, sites):
    con = constraints(V, sites)
    score = 0
    for v in product([(m, b) for b in range(0, 17, 2)
                      for m in range(0, b//2+1, 2)], repeat=sites):
        table = [[0, m, m, m, b] for m, b in v]
        if any(slack(table, q, bound) < 0 for q, bound in con):
            continue
        score += 1
        plane = [row[:] for row in table]
        for i in range(sites):
            increase(plane, con, i, 4, 16)
        assert slack(plane, *con[-1]) == 0
        for i in range(sites):
            for line in (1, 2, 3):
                increase(table, con, i, line, table[i][4]//2)
            assert sum(2*x < table[i][4] for x in table[i][1:4]) <= 1
        assert all(slack(table, q, bound) >= 0 for q, bound in con)
    return score

def h(x):
    return -x*log2(x) if x else 0.0

def binary(x):
    return h(x)+h(1-x)

def local():
    n = 0
    for a, b, c in product(range(21), repeat=3):
        d = 20-a-b-c
        if not 0 <= d <= 5:
            continue
        w = d/20
        z0 = (d+c)/20
        lower = min(z0, 1-z0)
        z = max(lower, (1+2*w)/3)
        total = binary(z) + 1-z + z*binary(w/z)
        assert total+1e-12 >= sum(h(x/20) for x in (a, b, c, d))
        assert binary(z)+1e-12 >= binary(z0)
        assert 2*binary((1-z)/2+w)+1e-12 >= total
        n += 1
    return n

if __name__ == '__main__':
    for sites in (1, 2):
        S = spaces(2*sites)
        print(sites, 'sites,', len(S), 'spaces,',
              sum(check(V, sites) for V in S), 'feasible cases')
    print(local(), 'one-site entropy comparisons')
