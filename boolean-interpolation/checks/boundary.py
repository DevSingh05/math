"""Test the complementary-degree proposition on small weighted cubes."""
from collections import Counter


def reduce_word(basis, value):
    while value:
        bit = value.bit_length()-1
        if bit not in basis:
            break
        value ^= basis[bit]
    return value


def span_basis(rows):
    basis = {}
    for word in rows:
        v = reduce_word(basis, word)
        if v:
            basis[v.bit_length()-1] = v
    return basis


def sums(rows):
    values = [0]
    for row in rows:
        values.extend([word ^ row for word in values])
    return values


def check(weights):
    size = 1 << len(weights)
    D = sum(weights)
    degree = [sum(a for j, a in enumerate(weights) if (x >> j) & 1)
              for x in range(size)]
    evaluations = [sum(1 << point for point in range(size) if point & x == x)
                   for x in range(size)]
    results = Counter()
    for e in range(1, D):
        lower = [row for x, row in enumerate(evaluations) if degree[x] < e]
        layer = [x for x in range(size) if degree[x] == e]
        if len(lower)+len(layer) > 18 or not layer:
            continue
        lower_words = sums(lower)
        top_rows = [evaluations[x] for x in layer]
        # Use complementary monomials, keeping the same order on both sides.
        opposite = sums(evaluations[x ^ (size-1)] for x in layer)
        g = D-e
        allowed = [row for x, row in enumerate(evaluations) if degree[x] < g]
        for x, top in enumerate(sums(top_rows)):
            if x == 0:
                continue
            f = min((top ^ q for q in lower_words), key=int.bit_count)
            results['lifts_examined'] += len(lower_words)
            restricted_outside = span_basis(row & ~f for row in lower+top_rows)
            assert len(restricted_outside) == len(lower)+len(layer)-1
            results['minimal_supports'] += 1
            basis = span_basis(row & f for row in allowed)
            assert len(basis) == f.bit_count()-1
            # For all larger opposite degrees this lower space contains R_g.
            if g < D:
                full = span_basis(row & f for i, row in enumerate(evaluations)
                                  if degree[i] <= g)
                assert len(full) == f.bit_count()
            for y, lift in enumerate(opposite):
                if y == 0:
                    continue
                parity = (x & y).bit_count() % 2
                assert (f & lift).bit_count() % 2 == parity
                disjoint_completion = (reduce_word(basis, lift & f) == 0)
                assert disjoint_completion == (parity == 0)
                results['pairs'] += 1
                results['admit_disjoint_lifts'] += disjoint_completion
    print(weights, dict(results))
    return results


if __name__ == "__main__":
    totals = Counter()
    for weights in [(1,)*5, (1,)*4+(2,), (1,)*4+(3,), (1,1,1,2,2),
                    (1,1,1,2,3), (1,1,1,1,3,3)]:
        totals.update(check(weights))
    print("All boundary checks passed.", dict(totals))

