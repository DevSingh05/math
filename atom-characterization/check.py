"""Finite checks for the atom argument. Run with Python 3.10 or later.

All lengths use exact fractions or integer counts on a stated dyadic grid.
The finite codebooks below check Kraft and the scan estimates. They do not
compute Kolmogorov complexity or test randomness or convergence.
"""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product


def require(condition, *data):
    if not condition:
        raise AssertionError(data)


def programs(depth):
    """All prefix-free tables of depth at most depth, with three outputs."""
    for label in range(3):
        yield (("", label),)
    if depth == 0:
        yield ()
        return
    smaller = list(programs(depth - 1))
    for left, right in product(smaller, repeat=2):
        yield tuple(("0" + p, n) for p, n in left) + tuple(
            ("1" + p, n) for p, n in right
        )


def check_tables():
    machines = list(programs(2))
    require(len(set(machines)) == 3 + (3 + (3 + 1) ** 2) ** 2)
    tables = set()
    for machine in machines:
        for p, _ in machine:
            require(sum(q.startswith(p) for q, _ in machine) == 1, machine)
        h = tuple(min((len(p) for p, k in machine if k == n), default=None)
                  for n in range(3))
        kraft = sum(Q(1, 2**len(p)) for p, _ in machine)
        shortest = sum(Q(1, 2**t) for t in h if t is not None)
        require(shortest <= kraft <= 1, machine)
        # Since the largest finite entry is 2, every column beyond 2
        # repeats column 2. Its entire geometric tail has weight 1/2.
        columns = sum(w for t in h if t is not None
                      for j, w in enumerate((1, Q(1, 2), Q(1, 2))) if t <= j)
        require(columns == 2 * shortest, h)
        tables.add(h)
    require((None, None, None) in tables and (0, None, None) in tables)
    print(f"Prefix codes: {len(machines)} machines, {len(tables)} shortest-length tables")
    return tables


def windows(increments, gains, q):
    """Lengths in units of 1/8. Keep open endpoints, including empty windows."""
    r = b = 0
    result = []
    for d, g in zip(increments, gains, strict=True):
        u = max(b, r)
        b = u + g / q
        result.append((u, b))
        r += d
    return result


def check_scans():
    count = hits = overshoots = 0
    # Stages have lengths 0,1,2 eighths, with every integral subgain.
    stages = [(d, g) for d in range(3) for g in range(d + 1)]
    for seq in product(stages, repeat=4):
        d, g = zip(*seq)
        if sum(d) >= 8:
            continue
        # A remaining third of one grid unit keeps the probe off endpoints.
        probe = sum(d) + Q(1, 3)
        for q in (Q(1, 2), Q(1, 4)):
            win = windows(d, g, q)
            # Independent suffix formula, tested at every intermediate stage.
            for m in range(1, 5):
                expected = max(sum(d[:j]) + sum(g[j:m]) / q for j in range(m))
                require(win[m - 1][1] == expected, d, g, q, m)
            large = any(sum(g[j:]) > q * (probe - sum(d[:j])) for j in range(4))
            crossings = sum(u < probe < v for u, v in win)
            require(crossings == int(large), d, g, q, probe)
            require(sum(v - u for u, v in win) == sum(g) / q, d, g, q)
            hits += crossings
            overshoots += int(win[-1][1] > 8)
            count += 1
    # At an endpoint the strict crossing conclusion can fail. The first
    # interval ends at 2 and the second starts there, so neither contains 2.
    edge = windows((1, 1), (1, 1), Q(1, 2))
    require(edge == [(0, 2), (2, 4)] and not any(u < 2 < v for u, v in edge))
    require(0 < hits < count and overshoots > 0)
    print(f"Moving endpoints: {count} scans, {hits} strict crossings, "
          f"{overshoots} ending beyond 1")


def assign_codes(requests):
    """Use a canonical prefix code after the least sufficient common shift."""
    cost = sum(Q(1, 2**length) for length, _ in requests)
    shift = 0
    while 2**shift < cost:
        shift += 1
    cursor = Q(0)
    shortest = {}
    words = []
    for length, n in sorted(requests):
        size = length + shift
        index = cursor * 2**size
        require(index.denominator == 1 and 0 <= index < 2**size, requests)
        word = format(int(index), f"0{size}b") if size else ""
        require(all(not word.startswith(prev) for prev in words), requests)
        words.append(word)
        cursor += Q(1, 2**size)
        shortest.setdefault(n, size)
    require(cursor == cost / 2**shift <= 1, requests)
    return shift, shortest


def check_codes(tables):
    """Combine three tables with relative weights 1,2,1 on three increments.

    At this grid resolution a strict majority has at least three units.
    This exceeds half the probe at 4 + 1/3 units, even with the last
    third of a unit unassigned. Each triple has its own finite codebook.
    """
    d = (1, 2, 1)
    probe = sum(d) + Q(1, 3)
    count = heavy = ties = requests_seen = 0
    # Columns 2,3,... have identical windows. A length-one request for
    # this group can be split by unary suffixes into lengths 2,3,...
    folded_lengths = (0, 1, 1)
    for triple in product(tables, repeat=3):
        requests = []
        required = []
        integral = Q(0)
        for n in range(3):
            for l, length in enumerate(folded_lengths):
                g = tuple(mass if h[n] is not None and h[n] <= l else 0
                          for mass, h in zip(d, triple))
                win = windows(d, g, Q(1, 2))
                for u, v in win:
                    integral += (v - u) / (8 * 2**length)
                    if u < probe < v:
                        requests.append((length, n))
                if 2 * sum(g) > sum(d):
                    require(any(u < probe < v for u, v in win), triple, n, l)
                    required.append((l, n))
                ties += int(2 * sum(g) == sum(d))
        expected = sum(Q(mass, 2) * sum(Q(1, 2**t) for t in h if t is not None)
                       for mass, h in zip(d, triple))
        require(integral == expected <= 4 * Q(sum(d), 8), triple)
        shift, codes = assign_codes(requests)
        for l, n in required:
            require(n in codes and codes[n] <= l + shift, triple, l, n)
        for n, size in codes.items():
            deficient = sum(mass for mass, h in zip(d, triple)
                            if h[n] is not None and size > h[n] + shift)
            require(2 * deficient <= sum(d), triple, n, shift)
        count += 1
        heavy += len(required)
        requests_seen += len(requests)
    require(heavy > 0 and ties > 0 and requests_seen > 0)
    print(f"Weighted tables: {count} triples, {heavy} strict majorities, "
          f"{ties} exact ties, {requests_seen} folded requests")


@lru_cache(maxsize=None)
def cylinders(size):
    """Enumerate the whole dyadic tree down to single slots, coarsest first."""
    return tuple(tuple(((1 << (size >> l)) - 1) << (i * (size >> l))
                       for i in range(1 << l)) for l in range(size.bit_length()))


@lru_cache(maxsize=None)
def bad_union(size, used):
    # The final used set suffices by monotonicity. Every finer cylinder
    # lies in a singleton slot and has the same occupancy as that slot.
    bad = maximal = 0
    for level in cylinders(size):
        for cell in level:
            if 2 * (used & cell).bit_count() > cell.bit_count():
                if not cell & bad:
                    maximal += cell.bit_count()
                bad |= cell
    require(maximal == bad.bit_count() <= 2 * used.bit_count(), size, used)
    return bad


def check_allocation():
    count = suffixes = partial = half_used = exact_fit = backups = 0
    # v_s is the index of a forecast of length s. A slot has mass c/8,
    # where c = 2^(-k-1). A request for d_s/8 thus consumes d_s slots.
    for k in (0, 1):
        size = 8 * 2**(k + 1)
        tree = cylinders(size)
        for d in product(range(3), repeat=4):
            if sum(d) >= 8:
                continue
            for guesses in product(*(range(2**s) for s in range(4))):
                used = 0
                history = [0]
                for s, (amount, v) in enumerate(zip(d, guesses)):
                    if amount:
                        for l in range(s, -1, -1):
                            cell = tree[l][v >> (s - l)]
                            capacity = cell.bit_count()
                            occupied = (cell & used).bit_count()
                            if capacity >= 2 * amount and 2 * occupied <= capacity:
                                half_used += int(2 * occupied == capacity)
                                exact_fit += int(capacity == 2 * amount)
                                backups += int(l < s)
                                break
                        else:
                            raise AssertionError(("no eligible prefix", k, d, guesses, s))
                        available = cell & ~used
                        block = 0
                        for _ in range(amount):
                            slot = available & -available
                            block |= slot
                            available ^= slot
                        require(block.bit_count() == amount and not block & used,
                                k, d, guesses, s)
                        used |= block
                    history.append(used)
                require(used.bit_count() == sum(d), k, d, guesses)
                bad = bad_union(size, used)
                require(bad.bit_count() * 2**k <= size, k, d, guesses)
                for start in range(4):
                    # Only lengths already visible to every remaining forecast.
                    for l in range(start + 1):
                        for i, cell in enumerate(tree[l]):
                            if (cell & ~bad) == 0 or cell.bit_count() < 2 * max(d[start:]):
                                continue
                            success = sum(d[s] for s in range(start, 4)
                                          if guesses[s] >> (s - l) == i)
                            captured = (used & ~history[start] & cell).bit_count()
                            require(captured >= success, k, d, guesses, start, l, i)
                            suffixes += 1
                            partial += int(0 < success < sum(d[start:]))
                count += 1
    require(count == 2 * (3**4 - 1) * 64 and min(half_used, exact_fit, backups, partial) > 0)
    print(f"Allocation: {count} runs, {suffixes} eligible suffix checks, "
          f"{partial} with partial success")
    print(f"Boundary cases: {half_used} half-occupied choices, "
          f"{exact_fit} at the size threshold, {backups} shorter-prefix choices")


if __name__ == "__main__":
    all_tables = check_tables()
    check_scans()
    check_codes(all_tables)
    check_allocation()
    print("All finite checks passed.")
