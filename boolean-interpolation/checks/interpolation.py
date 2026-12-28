"""Finite entropy checks with integer products for binary and paired evaluations."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb, lcm, prod


# A score is the prime exponent vector of 2^(sample_count * entropy).
# Conditional entropy is a difference of scores. All comparisons are exact.
@lru_cache(None)
def factors(value):
    assert value > 0
    result = Counter()
    j = 2
    while j * j <= value:
        while value % j == 0:
            result[j] += 1
            value //= j
        j += 1
    if value > 1:
        result[value] += 1
    return result


def combine(*terms):
    result = Counter()
    for k, score in terms:
        for p, e in score.items():
            result[p] += k * e
    return result


def total(scores):
    result = Counter()
    for score in scores:
        result.update(score)
    return result


def entropy(items):
    n = len(items)
    result = combine((n, factors(n)))
    for count, multiplicity in Counter(Counter(items).values()).items():
        for p, e in factors(count).items():
            result[p] -= count * multiplicity * e
    return result


def delta(new, old):
    return combine((1, new), (-1, old))


@lru_cache(None)
def binary_bounds(p):
    # 2^lo <= p^1024 <= 2^hi, by integer bit lengths alone.
    power = p ** 1024
    lo = power.bit_length() - 1
    return lo, lo + int(power != 1 << lo)


def le(left, right):
    diff = delta(right, left)
    # Certify easy comparisons before constructing enormous products.
    if sum(e * binary_bounds(p)[int(e < 0)] for p, e in diff.items()) >= 0:
        return
    num = prod(p ** e for p, e in diff.items() if e > 0)
    den = prod(p ** (-e) for p, e in diff.items() if e < 0)
    assert num >= den


def submasks(mask):
    x = mask
    while True:
        yield x
        if not x:
            break
        x = (x-1) & mask


def generate(weights, degree):
    size = 1 << len(weights)
    wt = [sum(v for i, v in enumerate(weights) if x >> i & 1)
          for x in range(size)]
    top = [x for x in range(size) if wt[x] == degree]
    words = [(0, 0)]
    for x in range(size):
        if wt[x] <= degree:
            term = sum(1 << y for y in range(size) if y & x == x)
            mark = 1 << x if x in top else 0
            words += [(a | mark, f ^ term) for a, f in words]
    # Each top gets one admissible representative. Evaluate every candidate.
    binary = {}
    joint = {}
    counts = [0, 0]
    for a, f in words:
        if 3*f.bit_count() <= size:
            binary[a] = f
            counts[0] += 1
        for b, g in words:
            if f & g == 0:
                joint[a | (b << size)] = f | (g << size)
                counts[1] += 1
    return wt, top, len(words), counts, binary, joint


def check_family(weights, degree, wt, tops, paired, family):
    size = len(wt)
    n = weights.count(1)
    N = len(family)
    alphabet = 1 + int(paired)
    items = list(family)
    samples = list(family.values())
    duplicate = (1 << size) + 1 if paired else 1
    symbol_mask = lambda x: duplicate << x
    order = sorted(tops, key=lambda x: (x % 3, -x))
    c = {}
    previous = Counter()
    mask = 0
    for x in order:
        mask |= symbol_mask(x)
        nxt = entropy([a & mask for a in items])
        c[x] = delta(nxt, previous)
        previous = nxt
    assert not any(delta(previous, combine((N, factors(N)))).values())
    splits = stages = translates = core_translates = 0

    for t in range(1, n+1):
        s = [sum(comb(t, j) for j in range(i+1)) for i in range(t+1)]
        L = lcm(*s)
        expected = Counter()
        for indices in combinations(range(n), t):
            T = sum(1 << i for i in indices)
            selector = list(submasks(T))
            core = list(submasks((size-1) ^ T))
            info = [b for b in core if wt[b] <= degree]
            S = len(info)
            splits += 1
            for x in tops:
                expected[x] += Fraction(1, s[(x & T).bit_count()])
            # For every slice compute core coefficients directly by inversion
            # on the subcube. Keep both bits together for the paired family.
            truth = {}
            vector = {}
            full_entropy = Counter()
            for a in selector:
                truth[a] = [tuple(((f & symbol_mask(a | b)) >> (a | b))
                                  for b in core) for f in samples]
                symbols = [entropy(v) for v in zip(*truth[a])]
                complete = entropy(truth[a])
                full_entropy.update(complete)
                position = {b:i for i,b in enumerate(core)}
                for shift in core:
                    subset = [position[b ^ shift] for b in info]
                    # The translated values determine the entire slice.
                    observed = [tuple(row[k] for k in subset) for row in truth[a]]
                    assert not any(delta(entropy(observed), complete).values())
                    le(complete, total(symbols[k] for k in subset))
                    core_translates += 1
                vector[a] = []
                for row in truth[a]:
                    packed = 0
                    for u in core:
                        value = 0
                        for b in submasks(u):
                            value ^= row[position[b]]
                        assert not value or wt[u] <= degree
                        packed |= value << u
                    vector[a].append(packed)

            # H_2(1/3) = log_2(3) - 2/3. Paired words use three symbols.
            cap = {3: 3*N*S*len(selector)}
            if not paired:
                cap[2] = -2*N*S*len(selector)
            le(combine((3, full_entropy)), cap)
            u_scores = []
            prefix = Counter()
            local_before = {a: Counter() for a in selector}
            mask = 0
            for i in range(t+1):
                mask |= sum(symbol_mask(b) for b in core if wt[b] == degree-i)
                local = {a: [p & mask for p in vector[a]] for a in selector}
                point_scores = {}
                for a in selector:
                    now = entropy(local[a])
                    point_scores[a] = delta(now, local_before[a])
                    local_before[a] = now
                whole = list(zip(*(local[a] for a in selector)))
                now = entropy(whole)
                increment = delta(now, prefix)
                prefix = now
                ball = [a for a in selector if a.bit_count() <= i]
                assert len(ball) == s[i]
                for shift in selector:
                    observed = list(zip(*(local[a ^ shift] for a in ball)))
                    assert not any(delta(entropy(observed), now).values())
                    le(increment, total(point_scores[a ^ shift] for a in ball))
                    translates += 1
                u_scores.append(total(point_scores.values()))
                recovered = [x for x in tops if (x & T).bit_count() <= i]
                recovered_mask = sum(symbol_mask(x) for x in recovered)
                selected = [a & recovered_mask for a in items]
                assert len(set(zip(whole, selected))) == len(set(whole))
                le(total(c[x] for x in recovered), entropy(selected))
                le(entropy(selected), prefix)
                le(combine((len(selector), prefix)),
                   combine(*[(s[j], u_scores[j]) for j in range(i+1)]))
                stages += 1
            # Summation by parts after clearing all integer denominators.
            left = combine(*[(len(selector) * (L // s[(x & T).bit_count()]), c[x])
                             for x in tops])
            le(left, combine((L, total(u_scores))))
            le(total(u_scores), full_entropy)

        # Average every coefficient's weight over all selector sets.
        for x in tops:
            k = (x & ((1 << n)-1)).bit_count()
            prediction = sum(Fraction(comb(n-t,k-i)*comb(t,i), s[i]*comb(n,k))
                             for i in range(min(t,k)+1))
            assert expected[x] == comb(n,t)*prediction
    print('  alphabet bits', alphabet, 'distinct tops', N,
          'splits', splits, 'prefix checks', stages,
          'selector translates', translates, 'core translates', core_translates)
    return splits, stages, translates, core_translates


def check_coefficients(max_n):
    cases = 0
    for n in range(2, max_n+1):
        for t in range(1, n):
            m = n-t
            s = [sum(comb(t,j) for j in range(i+1)) for i in range(t+1)]
            for k in range((m+1)//2):
                core_size = sum(comb(m,j) for j in range(k+1))
                ratio = sum(Fraction(comb(m,k-i)*comb(t,i), s[i]*core_size)
                            for i in range(min(t,k)+1))
                assert ratio >= 1 - Fraction(2*k, t*(m-2*k+1))
                cases += 1
    print('Exact geometric lower bounds', cases)


if __name__ == '__main__':
    runs = []
    for weights, degree in [((1,1,1), 2), ((1,1,1,2), 2), ((1,1,2,2), 3),
                            ((1,1,1,1), 2), ((1,1,1,1,3), 2)]:
        wt, top, count, hits, binary, joint = generate(weights, degree)
        print('Weights', weights, 'degree', degree, 'words', count,
              'sparse words', hits[0], 'disjoint ordered pairs', hits[1])
        for paired, family in [(False, binary), (True, joint)]:
            runs.append(check_family(weights, degree, wt, top, paired, family))
    print('Combined split, prefix and translate counts', list(map(sum, zip(*runs))))
    check_coefficients(48)
    print('All entropy comparisons passed with integer products.')
