"""Exhaust finite instances of the interval and list estimates.

Run with Python 3.10 or newer. All comparisons use integers. These finite
checks do not test Martin-Löf randomness, computability or infinite limits.
"""

from collections import Counter
from itertools import product


def require(claim, *data):
    if not claim:
        raise AssertionError(data)


def cells(start, stop):
    """Bit i marks the open unit cell (i,i+1) between integer endpoints."""
    require(0 <= start <= stop)
    return ((1 << (stop - start)) - 1) << start


def scan(steps, active, p, q, count):
    """Scale lengths by 8p so that a threshold p/q requires no rounding."""
    scale = 8 * p
    starts, gains, windows = [], [], []
    right = -scale
    pos = occupied = detected = 0
    for i, step in enumerate(steps):
        starts.append(pos)
        gain = step if active & (1 << i) else 0
        gains.append(gain)
        left = max(pos, right)
        right = left + q * gain
        if step == 0:
            count["zero stages"] += 1
        if gain:
            if left > pos:
                count["previous overshoots"] += 1
            if right > scale:
                count["windows beyond one"] += 1
            windows.append((left, right))
            occupied |= cells(pos, pos + step * p)
            detected |= cells(left, right)
            # A new selected increment can already lie in a previous window.
            require(occupied & ~detected == 0, steps, active, i)
        pos += step * p
    require(pos <= scale)
    require(occupied.bit_count() == sum(gains) * p)
    require(detected.bit_count() == sum(gains) * q)
    surplus = (detected & ~occupied).bit_count()
    require(surplus * p == (q - p) * occupied.bit_count())
    require(surplus * q <= 2 * (q - p) * occupied.bit_count())

    # Every possible suffix. A strict trigger at a non-grid target above
    # the last stage must give an open hit. It suffices to check midpoints,
    # since all trigger thresholds and window boundaries are grid points.
    for j, start in enumerate(starts):
        end = start + q * sum(gains[j:])
        for t in range(pos, end):
            require(any(2 * a < 2 * t + 1 < 2 * b for a, b in windows),
                    steps, active, p, q, j, t)
            count["strict triggers"] += 1
        if end > pos:
            count["threshold ties"] += 1
            if all(not (a < end < b) for a, b in windows):
                count["ties without open hits"] += 1
    count["single scans"] += 1
    return occupied, detected


def histories():
    """Each four-stage list uses any subset of the three labels."""
    for lists in product(range(8), repeat=4):
        k = max(row.bit_count() for row in lists)
        # Use the least admissible width, which gives the strongest bound.
        masks = tuple(sum(1 << i for i, row in enumerate(lists) if row & (1 << u))
                      for u in range(3))
        yield k, masks


def lists_check(count):
    cases = list(histories())
    for steps in product(range(3), repeat=4):
        # The normalized increments are 0, 1/8 and 2/8.
        for p, q in ((1, 2), (2, 3), (3, 4), (7, 8)):
            table = [scan(steps, m, p, q, count) for m in range(16)]
            for k, (i, j, l) in cases:
                v, a = table[i]
                w, b = table[j]
                z, c = table[l]
                total = v.bit_count() + w.bit_count() + z.bit_count()
                require(total <= k * p * sum(steps))
                if k == 0:
                    bad = a | b | c
                elif k == 1:
                    require(((v & w) | (w & z) | (z & v)) == 0)
                    bad = (a & b) | (b & c) | (c & a)
                elif k == 2:
                    require((v & w & z) == 0)
                    bad = a & b & c
                else:
                    bad = 0
                overshoot = (a & ~v) | (b & ~w) | (c & ~z)
                require(bad & ~overshoot == 0, steps, i, j, l)
                # Verify the sharper factor (q-p)/p and the stated 2(1-p/q).
                require(p * bad.bit_count() <= (q - p) * total)
                require(q * bad.bit_count() <= 2 * (q - p) * k * (8 * p))
                count["list histories"] += 1
                if bad:
                    count["histories with excess"] += 1


def left_fraction_check(count):
    """A leftmost block of an interval cannot gain share in a final segment."""
    for length in range(1, 65):
        for accepted in range(length + 1):
            for cut in range(length + 1):
                retained = sum(i < accepted for i in range(cut, length))
                require(length * retained <= accepted * (length - cut))
                count["left fraction checks"] += 1


def main():
    count = Counter()
    lists_check(count)
    left_fraction_check(count)
    require(count["single scans"] == 3**4 * 4 * 2**4)
    require(count["list histories"] == 3**4 * 4 * 8**4)
    require(all(count[key] > 0 for key in (
        "previous overshoots", "windows beyond one", "histories with excess",
        "zero stages", "strict triggers", "ties without open hits")))
    for name in sorted(count):
        print(name, count[name])
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
