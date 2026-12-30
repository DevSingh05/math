"""Finite examples for Theorem 18.1. Run next to Loss.py with Python 3.10+.

The input indices are assumed unramified in the base field. For restricted
composition factors, allowed is the set of p whose PSL(2,p) is permitted.
Use None to allow every type. Use an empty set for a solvable normal closure.
"""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from Loss import factors, good, branch, maximal_cost, loss


def costs(p, trace=False, tower=False, allowed=None):
    """Return the list at one qualifying prime index."""
    if not good(p):
        raise ValueError("Index outside the set of Theorem 4.1")
    if not trace:
        side, m, _, _ = branch(p)
        if side == "A":
            (small,) = factors(m)
            return (small,) if tower else (small, p * p)
    if tower or (allowed is not None and p not in allowed):
        return (2,)
    return (2, *maximal_cost(p))


def optimum(d, weights, **rules):
    """Largest affordable weight and one selection of (index, cost) pairs."""
    if type(d) is not int or d <= 0 or any(w < 0 for w in weights.values()):
        raise ValueError("Use a positive degree and nonnegative weights")
    states = {1: (0, ())}
    for p, w in sorted(weights.items()):
        choices = costs(p, **rules)
        updated = states.copy()
        for used, (score, chosen) in states.items():
            for cost in choices:
                total = used * cost
                if d % total == 0 and (
                    total not in updated or updated[total][0] < score + w
                ):
                    updated[total] = score + w, chosen + ((p, cost),)
        states = updated
    return max(states.values(), key=lambda v: v[0])


def full(d, trace=False, tower=False, allowed=None):
    """Corollary 18.3 over the rationals, including the type restriction."""
    if type(d) is not int or d <= 0:
        raise ValueError("The field degree must be a positive integer")
    small = (2,) if trace else (2, 3, 5, 7)
    fac = factors(d)
    count = sum(fac.get(r, 0) for r in small)
    if tower:
        return count
    rem = prod(r**e for r, e in fac.items() if r not in small)
    return (
        count
        + optimum(
            rem, {p: 1 for p in factors(rem) if good(p)}, trace=trace, allowed=allowed
        )[0]
    )


if __name__ == "__main__":
    a, b = 47, 67
    d = a * a * 12529
    for trace in (False, True):
        row = tuple(
            full(d, trace=trace, **rule)
            for rule in (dict(tower=True), dict(allowed=set()), dict(allowed={b}), {})
        )
        print("Trace" if trace else "Polynomial", "at degree", d, row)
        assert row == ((0, 0, 1, 1) if trace else (0, 1, 2, 2))
        for deg in (1, 105, 2209, 12529, d, 16 * 105 * d):
            assert full(deg, trace=trace) == loss(deg, trace=trace)
    # Check the finite weighted computation by enumerating selections directly.
    indices = [p for p in range(24, 220) if good(p)][:7]
    assert a in indices and b in indices
    weights = {p: Q(p, 11) for p in indices}
    checked = 0
    for trace in (False, True):
        for rule in (dict(tower=True), dict(allowed=set()), dict(allowed={b}), {}):
            options = {p: costs(p, trace=trace, **rule) for p in indices}
            for deg in (1, 2, 6, 105, 1081, 2209, 12529, d, 16 * 105 * d):
                got, selection = optimum(deg, weights, trace=trace, **rule)
                best = 0
                for size in range(len(indices) + 1):
                    for subset in combinations(indices, size):
                        if any(
                            deg % prod(t) == 0
                            for t in product(*(options[p] for p in subset))
                        ):
                            best = max(best, sum(weights[p] for p in subset))
                assert got == best == sum(weights[p] for p, _ in selection)
                assert deg % prod(c for _, c in selection) == 0
                assert len(set(p for p, _ in selection)) == len(selection)
                checked += 1
    print(checked, "weighted comparisons on", indices)
