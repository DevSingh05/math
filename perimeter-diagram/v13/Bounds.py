"""Certificate for every contact triple outside two rectangles.

Run with Two.py and Weights.json in the same directory.
No optimization software is needed to check the certificate.
"""

from collections import Counter
from functools import lru_cache

from pathlib import Path
import json

from Two import I, S, num

PI = I(31415926535897932384626433832, 31415926535897932384626433833)
D = 8192
P = 10**12
t = I(4907077588977218154199790000, 4907077588977218154199800000)
R = I(5046144344189875506194280000, 5046144344189875506194290000)
B = (1 - t) / (1 - 2 * t)
T = R / (1 - 2 * t)
target = I(27251861738 * (S // 10**10))
zero = num(0)


def wave(x, first):
    assert 0 <= x.lo <= x.hi <= PI.hi
    z = x * x
    value = term = x if first else num(1)
    for j in range(1, 33):
        i = 2 * j + first
        term = term * z / (i * (i - 1))
        value = value + term if j % 2 == 0 else value - term
    return I(value.lo - 1, value.hi + 1)


@lru_cache(None)
def trig(n, grid=False):
    x = PI * n / D if grid else I(n * (S // P))
    return wave(x, 0), wave(x, 1)


@lru_cache(None)
def segment(h):
    return trig(h, True)[1] / (1 + trig(h, True)[0])


def check_record(record):
    angles, ia, ir, values = record
    n = len(angles)
    N = 2 * n
    assert n >= 4 and angles[0] == 0 and angles[-1] < D
    assert all(type(x) == int for x in angles)
    assert len(ia) == len(ir) == N and all(x in (0, 1, 2) for x in ia + ir)
    assert all(type(x) == int and x >= 0 for x in values) and len(values) == 9 * n
    gaps = [y - x for x, y in zip(angles, angles[1:] + [D])]
    assert min(gaps) > 0 and max(gaps) <= D // 16
    steps = gaps * 2
    nodes = [trig(j, True) for j in angles]
    nodes = nodes + [(-x, -y) for x, y in nodes]
    weights = [I(x * (S // 10**14)) for x in values]
    convex, pair, integral, arc, atom, cap = [
        weights[l * n : r * n]
        for l, r in ((0, 2), (2, 3), (3, 4), (4, 6), (6, 8), (8, 9))
    ]
    charge = [zero] * N
    vectors = [[zero, zero] for _ in range(3)]
    constant = sum(pair, zero)
    for j in range(N):
        a = (j - 1) % N
        b = (j + 1) % N
        k = j % n
        # Point bounds and the two adjacent supports.
        charge[j] += convex[j] + atom[j] + pair[k]
        den = trig(steps[a] + steps[j], True)[1]
        charge[a] -= convex[j] * (trig(steps[j], True)[1] / den)
        charge[b] -= convex[j] * (trig(steps[a], True)[1] / den)
        tau = segment(steps[j])
        length = PI * steps[j] / D
        mult = tau * (integral[k] + arc[(j + n) % N])
        charge[j] -= mult
        charge[b] -= mult
        constant += B * (atom[j] + length * arc[j])
        for c in (0, 1):
            vectors[ia[j]][c] += atom[j] * nodes[j][c]
            vectors[ir[j]][c] += arc[j] * tau * (nodes[j][c] + nodes[b][c])
        if j < n:
            rem = 1 - cap[j] - integral[j] - arc[j] - arc[j + n]
            constant += length * (cap[j] + I(max(0, rem.hi)))
    constant += I(sum(max(0, -x.lo) for x in charge))
    v, w, h = vectors
    return (constant, T * (v[0] + w[0]), T * (w[1] - v[1]), -T * h[0], T * h[1])


def endpoint(a, b, x):
    c, s = trig(x)
    return (a * c + b * s).hi


counts = Counter()


def visit(box, tree, records):
    a, b, c, d = box
    if type(tree) == list:
        i, z, left, right = tree
        assert i in (0, 1) and type(z) == int
        if i == 0:
            assert a < z < b
            visit((a, z, c, d), left, records)
            visit((z, b, c, d), right, records)
        else:
            assert c < z < d
            visit((a, b, c, z), left, records)
            visit((a, b, z, d), right, records)
        return
    assert type(tree) == int
    if tree == -1:
        assert (3 * b - c) * (S // P) < PI.lo
        counts["outside"] += 1
    elif tree == -2:
        assert 1202000000000 <= a and b <= 1207000000000 and d <= 4000000000
        counts["full"] += 1
    elif tree == -3:
        assert a >= 1435420000000 and c >= 153000000000 and d <= 156900000000
        counts["merger"] += 1
    else:
        assert 0 <= tree < len(records)
        h, i, j, k, l = records[tree]
        m = max(endpoint(i, j, v) for v in (a, b))
        n = max(endpoint(k, l, v) for v in (c, d))
        assert max(m, n) < 0
        assert h.hi + m + n < target.lo, (box, tree, h.hi + m + n - target.lo)
        counts["strict"] += 1


def main():
    data = json.loads(Path(__file__).with_name("Weights.json").read_text())
    rows = [check_record(t) for t in data["tests"]]
    U, Q = data["u"], data["q"]
    assert U == [
        1047197550000,
        1202000000000,
        1207000000000,
        1435420000000,
        1435456409084,
    ]
    assert Q == [0, 4000000000, 153000000000, 156900000000, 1165000000000]
    assert 3 * U[0] * (S // P) < PI.lo
    assert 3 * U[-1] * (S // P) - PI.lo < Q[-1] * (S // P)
    assert num(1) < 2 * R * trig(U[-1])[1]
    assert len(data["trees"]) == 16
    for i in range(4):
        for j in range(4):
            visit((U[i], U[i + 1], Q[j], Q[j + 1]), data["trees"][4 * i + j], rows)
    print("Verified", len(rows), "support bounds and", counts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
