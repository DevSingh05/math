"""Finite checks for independent successes, sparse free bits and overlap counts."""
from fractions import Fraction as F
from itertools import product
from math import prod


def products():
    tested = 0
    for nums in product(range(5), repeat=5):
        if sum(nums) >= 8:
            continue
        ds = [F(a, 8) for a in nums]
        p = prod(1-x for x in ds)
        assert p >= 1-sum(ds) > 0
        for j in range(6):
            q = prod(1-x for x in ds[:j])
            tail = sum(ds[j:])
            assert p*tail <= q-p <= q*tail
            assert 0 <= q-p-p*tail <= tail**2
            tested += 1
    return tested


def counts():
    # Three arbitrary events on four equiprobable outcomes, including
    # repetitions, empty events, and fully overlapping events.
    tested = 0
    for events in product(range(16), repeat=3):
        hits = [[(x >> a) & 1 for x in events] for a in range(4)]
        sizes = [sum(row) for row in hits]
        pair_sum = sum((x & y).bit_count() for j, x in enumerate(events)
                       for y in events[j+1:])
        assert sum(k*k for k in sizes) == sum(sizes) + 2*pair_sum
        for j in range(4):
            early = [sum(row[:j]) for row in hits]
            level = [sum(i < k <= l for i, l in zip(early, sizes)) for k in (1, 2, 3)]
            assert sum(level) == sum(x.bit_count() for x in events[j:])
            weighted = sum(i*x for i, x in enumerate(level, 1))
            assert weighted == sum(l*(l+1)//2 - i*(i+1)//2
                                   for i, l in zip(early, sizes))
            for m in range(4):
                assert (m+1)*sum(level[m:]) <= weighted
            tested += 1
    return tested


def free_bits():
    prefixes = {0}
    for i in range(1, 513):
        bits = (0, 1) if (i & (i-1)) == 0 else (i % 2,)
        prefixes = {2*n + b for n in prefixes for b in bits}
        assert len(prefixes) == 2**i.bit_length() <= 2*i


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without Python optimization.')
    print(products(), 'product cutoffs')
    print(counts(), 'event and cutoff combinations')
    free_bits()
    print('Prefix counts checked through 512 bits')
