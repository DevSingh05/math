"""Finite binary checks for the filtered decomposition on pairs of bits."""

from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random


def check(ok, *case):
    if not ok:
        raise ArithmeticError(case)


@lru_cache(None)
def monomials(bits):
    """Bit x of table[u] evaluates the square-free monomial u at x."""
    size = 1 << bits
    ones = (1 << size) - 1
    table = [ones]
    for j in range(bits):
        step = 1 << j
        mask = (ones // ((1 << step) + 1)) << step
        table += [v & mask for v in table]
    return table


def split(pairs):
    """Check the filtered basis and coordinate actions in truth tables."""
    t = monomials(2*pairs)
    z = [t[3 << (2*j)] for j in range(pairs)]
    labels = [sum(((v >> x) & 1) << j for j, v in enumerate(z))
              for x in range(len(t))]
    counts = Counter()
    seen = set()
    for pattern in product(range(3), repeat=pairs):
        # 0 means free. 1 and 2 select the two singleton modules.
        base = t[0]
        for j, u in enumerate(pattern):
            if u:
                base &= t[0] ^ t[u << (2*j)]
        free = [j for j, u in enumerate(pattern) if not u]
        f = len(free)
        vectors = [base]
        for j in free:
            vectors += [v & z[j] for v in vectors]
        for m, v in enumerate(vectors):
            for j in range(pairs):
                wanted = 0 if pattern[j] else vectors[m | (1 << free.index(j))]
                check(v & z[j] == wanted, "action", pattern, m, j)
            # Invert evaluation by the binary subset transform.
            coeff = v
            for j in range(2*pairs):
                step = 1 << j
                coeff ^= (coeff << step) & t[step]
            degree = pairs - f + 2*m.bit_count()
            top = []
            while coeff:
                k = coeff.bit_length() - 1
                coeff ^= 1 << k
                check(k.bit_count() <= degree, "degree", pattern, m)
                if k.bit_count() == degree:
                    top.append(k)
            check(len(top) == 1 and top[0] not in seen, "leading term", pattern, m)
            seen.add(top[0])
            counts[sum(((m >> i) & 1) << j for i, j in enumerate(free))] += 1
    check(len(seen) == len(t), "basis size", pairs)
    check(counts == Counter(labels), "label counts", pairs)
    return labels


def ranks(bits, tests):
    """Test each pair of scalar monomial columns, in order of degree."""
    # One four-bit integer represents a two-by-two matrix, in row order.
    size = 1 << bits
    masks = [sum(((u >> i) & 1) << x for x, u in enumerate(tests))
             for i in range(4)]
    images = [masks[i] | (masks[i+2] << size) for i in (0, 1)]
    table = monomials(bits)
    pivots = {}
    profile = [0] * (bits+2)  # degree -1 through bits
    for m in sorted(range(size), key=int.bit_count):
        mask = table[m] | (table[m] << size)
        for image in images:
            v = mask & image
            while v:
                i = v.bit_length()
                if i not in pivots:
                    pivots[i] = v
                    break
                v ^= pivots[i]
        profile[m.bit_count()+1] = len(pivots)
    return profile


def predicted(pairs, tests):
    total = [0] * (2*pairs+2)
    for free in range(1 << pairs):
        f = free.bit_count()
        shift = pairs - f
        small = ranks(f, [u for z, u in enumerate(tests) if not z & ~free])
        for d in range(shift, 2*pairs+1):
            k = min(f, (d-shift)//2)
            total[d+1] += (1 << shift) * small[k+1]
    return total


# Zero, the three binary lines, and the full space.
SPACES = (0, 1, 2, 3, 9)


def symmetry():
    """One pair. Exhaust all local tests and all uniform subspace laws."""
    # Each law is uniform on the annihilator of the given row space.
    # Entropy deficit is the dimension of the intersection with that space.
    forms = {0: {0}, 1: {0, 1}, 2: {0, 2}, 3: {0, 3}, 9: {0, 1, 2, 3}}
    profiles = [(t, ranks(2, t)) for t in product(SPACES, repeat=4)]
    count = 0
    for lo, hi in product(SPACES, repeat=2):
        law = (lo, lo, lo, hi)
        scores = []
        for t, r in profiles:
            g = sum(len(forms[a] & forms[b]).bit_length()-1 for a, b in zip(t, law))
            scores.append((t, [2*g-r[i//2]-r[(i+1)//2] for i in range(7)]))
        for i in range(7):  # Actual rates and adjacent midpoints.
            best = max(v[i] for t, v in scores)
            opts = [t for t, v in scores if v[i] == best]
            joined = []
            for site in zip(*opts):
                union = set().union(*(forms[a] for a in site))
                joined.append(next(a for a in SPACES if union <= forms[a]))
            check(tuple(joined) in opts and joined[0] == joined[1] == joined[2],
                  "largest invariant maximizer", law, i)
            count += 1
    print(f"One pair, {count} law and rate choices, {len(profiles)} tests per choice")


def main():
    rng = Random(7031)
    for p, samples in enumerate((0, 0, 0, 128, 64, 16, 4)):
        if p == 0:
            continue
        labels = split(p)
        if p <= 2:
            cases = product(range(16) if p == 1 else SPACES, repeat=1 << p)
        else:
            cases = [tuple(rng.randrange(16) for z in range(1 << p))
                     for _ in range(samples)]
        for count, t in enumerate(cases, 1):
            actual = ranks(2*p, [t[z] for z in labels])
            check(actual == predicted(p, t), "rank identity", p, t)
        print(f"{p} pairs, {4**p} basis vectors, {count} rank profiles")
    symmetry()


if __name__ == "__main__":
    main()
