"""Direct verification of the two layer identities in Section 50."""
from itertools import combinations
from math import comb
from random import Random


def all_bases(d):
    for size in range(d + 1):
        for pivots in combinations(range(d), size):
            free = [(i, j) for i, p in enumerate(pivots)
                    for j in range(p + 1, d) if j not in pivots]
            for t in range(1 << len(free)):
                rows = [1 << j for j in pivots]
                for bit, (i, j) in enumerate(free):
                    if t >> bit & 1:
                        rows[i] |= 1 << j
                yield rows


def echelon(rows):
    kept = {}
    for row in rows:
        while row:
            key = row.bit_length()
            if key in kept:
                row ^= kept[key]
            else:
                kept[key] = row
                break
    return list(kept.values())


def layer_order(n):
    # Coefficient bits are subset masks in row x followed by subset masks in y.
    # Permute so that the highest bit first compares degree, then x before y.
    N = 1 << n
    indices = sorted(range(2 * N), key=lambda i: ((i % N).bit_count(), i < N, i % N))
    target = [0] * (2 * N)
    for bit, i in enumerate(indices):
        target[i] = 1 << bit
    if n <= 3:
        tab = [0]
        for new_bit in target:
            tab.extend([v | new_bit for v in tab])
        return tab.__getitem__

    def permute(row):
        return sum(bit for i, bit in enumerate(target) if row >> i & 1)
    return permute


def statistics(rows, n, permute, need_excess):
    basis = echelon(permute(v) for v in rows)
    start = 0
    out = []
    for k in range(n + 1):
        D = comb(n, k)
        stop = start + 2 * D
        W = [v >> start for v in basis if start < v.bit_length() <= stop]
        H = [v for v in W if not v >> D]
        q = 2 * D - len(W)
        b = D - len(H)
        if need_excess:
            L = [v >> D for v in W]
            e = len(echelon(H + L)) - len(H)
            out.append((q, b, e))
        else:
            out.append((q, b))
        start = stop
    return out


def verify(n, data):
    N = 1 << n
    base, expanded = layer_order(n), layer_order(n + 1)
    count = 0
    strict = 0
    for rows in data:
        enlarged = []
        for v in rows:
            x, y = v % (1 << N), v >> N
            # Direct sum of (1+u)(x,y) and u(x,y+x) with independent coefficients.
            low = x | (y << (2 * N))
            high = x | ((x ^ y) << (2 * N))
            enlarged.extend([low ^ (low << N), high << N])
        orig = statistics(rows, n, base, True) + [(0, 0, 0)]
        new = statistics(enlarged, n + 1, expanded, False)
        for k, (q_new, b_new) in enumerate(new):
            q, b, e = orig[k]
            q_prev, b_prev, e_prev = orig[k - 1]
            if q_new != q + q_prev + e - e_prev:
                raise AssertionError(("pair identity", n, rows, k))
            if b_new != b + b_prev - e_prev:
                raise AssertionError(("axis identity", n, rows, k))
            if b_new > q_prev + b - b_prev:
                raise AssertionError(("axis bound", n, rows, k))
            strict += int(b_new < q_prev + b - b_prev)
        count += 1
    return count, strict


def main():
    for n, total in enumerate([5, 67, 417199]):
        count, strict = verify(n, all_bases(2 << n))
        if count != total:
            raise AssertionError(("enumeration", n, count, total))
        print(f"{n} bits, all {count} subspaces, {strict} strict layer bounds")
    rng = Random(4026)
    for n in [3, 4, 5]:
        width = 2 << n
        data = ([rng.getrandbits(width) for j in range(rng.randrange(width + 1))]
                for i in range(1000))
        count, strict = verify(n, data)
        print(f"{n} bits, {count} samples, {strict} strict layer bounds")


if __name__ == "__main__":
    main()
