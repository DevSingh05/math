"""Exact finite comparisons for the colored-count cut formula."""
from collections import deque
from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product
from math import comb, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def max_flow(arcs, source, sink):
    """Integral augmenting paths, starting from zero flow."""
    capacity = {source: {}, sink: {}}

    def add(u, v, c):
        row = capacity.setdefault(u, {})
        row[v] = row.get(v, 0) + c

    for u, v, c in arcs:
        assert isinstance(c, int) and c >= 0
        add(u, v, c)
        add(v, u, 0)
    flow = 0
    while True:
        pred = {source: source}
        queue = deque([source])
        while queue and sink not in pred:
            u = queue.popleft()
            for v, c in capacity[u].items():
                if c > 0 and v not in pred:
                    pred[v] = u
                    queue.append(v)
        if sink not in pred:
            return flow, set(pred)
        v, path = sink, []
        while v != source:
            u = pred[v]
            path.append((u, v))
            v = u
        change = min(capacity[u][v] for u, v in path)
        for u, v in path:
            capacity[u][v] -= change
            capacity[v][u] += change
        flow += change


def color_law(h, retention):
    """Pairs of retained and discarded counts, in list order."""
    law = {}
    for retained in product(*(range(k + 1) for k in h)):
        color = tuple(v for k, j in zip(h, retained) for v in (j, k-j))
        law[color] = prod(comb(k, j)*p**j*(1-p)**(k-j)
                          for k, j, p in zip(h, retained, retention))
    assert sum(law.values()) == 1
    return law


def dominates(c, a):
    return all(x >= y for x, y in zip(c, a))


def admissible(colors, layers):
    """Enumerate all threshold vectors. Check all comparable pairs directly."""
    active = [c for c in colors if any(c[::2])]
    pairs = [(i, j) for i, c in enumerate(active)
             for j, a in enumerate(active) if c != a and dominates(c, a)]
    for ends in product(range(layers + 1), repeat=len(active)):
        if all(ends[i] >= ends[j] for i, j in pairs):
            yield dict(zip(active, ends))


def conditional_masses(ends, laws, layers):
    return tuple(tuple(sum(v for c, v in law.items() if j < ends.get(c, 0))
                       for law in laws) for j in range(layers))


def direct(masses, rates, weights):
    return sum(z * (a - 2*min(a, t)) for row, t, w in zip(masses, rates, weights)
               for a, z in zip(row, w))


def via_graph(laws, colors, raw_limit, rates, weights):
    # All costs, conditional masses and rates use the same integer scale.
    scale = sum(laws[0].values())
    hard = 1 + 3*scale*sum(map(sum, weights))
    source, sink = 'one', 'zero'
    arcs = []
    base = 0
    for j, t in enumerate(rates):
        for i, law in enumerate(laws):
            y = (j, i)
            weight = weights[j][i]
            reward = (scale-2*t)*weight
            if reward >= 0:
                arcs.append((source, y, reward))
                base += reward
            else:
                arcs.append((y, sink, -reward))
            for c, p in law.items():
                x = (j, c)
                arcs.extend([(x, y, weight*p), (y, x, weight*p)])
        for c in colors:
            if not any(c[::2]):
                arcs.append(((j, c), sink, hard))
            if j:
                arcs.append(((j, c), (j-1, c), hard))
            if sum(c) < raw_limit:
                for i in range(len(c)):
                    larger = c[:i] + (c[i]+1,) + c[i+1:]
                    arcs.append(((j, c), (j, larger), hard))
    flow, ones = max_flow(arcs, source, sink)
    assert flow == sum(w for u, v, w in arcs if u in ones and v not in ones)
    assert flow < hard
    ends = {c: sum((j, c) in ones for j in range(len(rates))) for c in colors}
    for c in colors:
        assert not ends[c] or any(c[::2])
        assert all((j < ends[c]) == ((j, c) in ones) for j in range(len(rates)))
        assert all(ends[c] >= ends[a] for a in colors if dominates(c, a))
    value = base - flow
    assert value == direct(conditional_masses(ends, laws, len(rates)), rates, weights)
    return value


def check(lists, limit, layers):
    raw = [h for h in product(range(limit+1), repeat=lists) if sum(h) <= limit]
    probabilities = (Fraction(1, 3), Fraction(1, 2), Fraction(2, 3))
    family_count = examples = positive = 0
    for retention in product(probabilities, repeat=lists):
        den = 6*prod(p.denominator**limit for p in retention)
        laws = [{c: int(v*den) for c, v in color_law(h, retention).items()} for h in raw]
        assert all(sum(w.values()) == den for w in laws)
        colors = [c for law in laws for c in law]
        assert len(colors) == len(set(colors))
        all_masses = [conditional_masses(e, laws, layers) for e in admissible(colors, layers)]
        family_count = len(all_masses)
        # Arbitrary nonnegative masses include degenerate and asymmetric cases.
        weights = [
            [[1 for h in raw] for j in range(layers)],
            [[(j+2)*(i+1) % 7 for i, h in enumerate(raw)] for j in range(layers)],
            [[1+(5*i+3*j) % 11 for i, h in enumerate(raw)] for j in range(layers)],
        ]
        for rates in combinations_with_replacement([den, 2*den//3, den//2, den//3, 0], layers):
            for w in weights:
                want = max(direct(a, rates, w) for a in all_masses)
                got = via_graph(laws, colors, limit, rates, w)
                assert want == got, (retention, rates, w, want, got)
                positive += int(got > 0)
                examples += 1
    print("Lists", lists, "layers", layers, "raw count cap", limit)
    print(family_count, "threshold families,", examples, "cut comparisons,", positive, "positive optima")
    return examples


def check_prices():
    """Compare all price-filling orders with integration of upper level sets."""
    tested = 0
    for p, q in product((1, 2, 3), repeat=2):
        # Two hits, one from each list, with retention probabilities p/4 and q/4.
        weights = [(4-p)*(4-q), p*(4-q), (4-p)*q, p*q]
        for f in product(range(4), repeat=4):
            for cap in (0, 3, 8, 15, 16):
                layers = sum(min(cap, sum(w for w, t in zip(weights, f) if t >= k))
                             for k in (1, 2, 3))
                best = 0
                for order in permutations(range(4)):
                    left = cap
                    paid = 0
                    for i in order:
                        x = min(weights[i], left)
                        paid += f[i]*x
                        left -= x
                    best = max(best, paid)
                assert layers == best
                tested += 1
    print(tested, "price comparisons passed")


def check_closures():
    """Cross-layer inequalities permit at most one changed layer per color."""
    colors = [(1, 0), (2, 0), (1, 1)]
    sets = [set(c for i, c in enumerate(colors) if mask >> i & 1) for mask in range(8)]
    tested = 0
    for chosen in product(sets, repeat=4):
        closed = [{c for c in colors if any(dominates(c, a) for a in given)}
                  for given in chosen]
        if not all(right <= left for left, right in zip(chosen, closed[1:])):
            continue
        assert all(right <= left for left, right in zip(closed, closed[1:]))
        for c in colors:
            assert sum(c in after-before for before, after in zip(chosen, closed)) <= 1
        tested += 1
    print(tested, "ordered closure comparisons passed")


if __name__ == "__main__":
    total = check(1, 3, 3) + check(2, 2, 2)
    print(total, "exact comparisons passed")
    check_prices()
    check_closures()
