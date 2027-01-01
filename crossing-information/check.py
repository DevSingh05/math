"""Finite checks for the crossing experiment. Run with Python 3.10 or later.

All decisions use integers and fractions. The tests check inequalities,
moment identities and a small discrete error law. They do not solve the
field equations, check the geometric construction or establish infinite
record recovery.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product


def require(condition, *case):
    if not condition:
        raise AssertionError(case)


def polynomial_tests(count):
    # At sample i the polynomial has length i+1. Use a common denominator
    # base*d**length for coefficients digit/base and radius 1/d.
    # The largest permitted error in these units is exactly base.
    for base, max_length in [(1, 7), (2, 5)]:
        for length in range(1, max_length + 1):
            words = list(product(range(base + 1), repeat=length))
            for d in sorted({2, 2 * length, 16, 37}):
                powers = [d ** (length - k) for k in range(length + 1)]
                totals = {}
                for word in words:
                    prefixes = [0]
                    for k, digit in enumerate(word):
                        prefixes.append(prefixes[-1] + digit * powers[k])
                    full = totals[word] = prefixes[-1]
                    for k, partial in enumerate(prefixes):
                        require(0 <= full - partial <= 2 * base * (powers[k] - 1),
                                "tail", word, d, k)
                        for error in (-base, base):
                            require(abs(full + error - partial) <= 2 * base * powers[k],
                                    "perturbed tail", word, d, k, error)
                            count["perturbed prefix bounds"] += 1

                # Check all four corners of the two independent error
                # intervals, including the two cases of opposite signs.
                for a, b in combinations(words, 2):
                    h = next(k for k in range(length) if a[k] != b[k])
                    lead = (a[h] - b[h]) * powers[h]
                    allowance = 4 * base * powers[h + 1]
                    for ea, eb in product((-base, base), repeat=2):
                        gap = totals[a] + ea - totals[b] - eb
                        require(abs(gap - lead) <= allowance, "gap", a, b, d, ea, eb)
                        require(gap**2 <= 16 * (base * powers[h])**2,
                                "energy", a, b, d, ea, eb)
                        if abs(lead) > allowance:
                            require(gap * lead > 0, "sign", a, b, d, ea, eb)
                            count["certified gap signs"] += 1
                        if gap == 0:
                            count["permitted early collisions"] += 1
                        count["gap and energy bounds"] += 1
    require(count["permitted early collisions"] > 0, "expected an early tie")


def polynomial(coefficients, x):
    total = Q(0)
    for value in reversed(coefficients):
        total = x * total + value
    return total


def projection_tests(count):
    # Work with the original observations H+s*polynomial+noise. Assume
    # lower coefficients have already been recovered, as in one induction step.
    for h in range(5):
        for offsets in [(0, 1, 2), (1, 3, 4, 7)]:
            block = [h + j for j in offsets]
            u = {i: Q(1, 2 * (i + 1)) for i in block}
            scale = {i: Q(1 + i % 3, (i + 2)**2) for i in block}
            baseline = {i: Q((-1)**i, i + 1) for i in block}
            sigma = {i: Q(2 + i % 3, 2**(i + 1)) for i in block}
            w = {i: 1 / sigma[i]**2 for i in block}
            weight = {i: w[i] * scale[i]**2 for i in block}
            column = {i: scale[i] * u[i]**h for i in block}
            energy = sum(weight[i] * u[i]**(2*h) for i in block)
            require(energy == sum(w[i] * column[i]**2 for i in block) > 0, block, h)

            def project(residual):
                return sum(w[i] * column[i] * residual[i] for i in block) / energy

            for pattern in [(0, 1), (1, 0), (Q(1, 2), 1, 0), (1,)]:
                c = [pattern[j % len(pattern)] for j in range(max(block) + 1)]
                for sign in (-1, 1):
                    residual = {}
                    for i in block:
                        f = polynomial(c[:i+1], u[i]) + sign * u[i]**(i+1)
                        raw = baseline[i] + scale[i] * f
                        lower = polynomial(c[:h], u[i])
                        residual[i] = raw - baseline[i] - scale[i] * lower
                    estimate = project(residual)
                    normalized = sum(weight[i] * u[i]**h * residual[i] / scale[i]
                                     for i in block) / energy
                    normal = sum(w[i] * column[i] * (residual[i] - estimate * column[i])
                                 for i in block)
                    require(normalized == estimate and normal == 0, "regression", h, block)
                    require(abs(estimate - c[h]) <= 2 * max(u.values()), "bias", h, block)

                    # Independent equiprobable signs have the required raw
                    # second moments. No Gaussian tail simulation is needed.
                    errors = []
                    for signs in product((-1, 1), repeat=len(block)):
                        noisy = {i: residual[i] + z * sigma[i] for i, z in zip(block, signs)}
                        errors.append(project(noisy) - estimate)
                    require(sum(errors) == 0, "mean", h, block)
                    require(sum(e**2 for e in errors) / len(errors) == 1 / energy,
                            "variance", h, block)
                    count["regression and variance identities"] += 1
                    count["noise sign vectors"] += len(errors)


def threshold_tests(count):
    # Strip off the constant 2^(-2h) and compare finite dyadic blocks
    # just below, on and just above the harmonic boundary.
    for h in range(7):
        for j in range(6):
            start = 2**j
            for q in (2*h - 2, 2*h - 1, 2*h):
                total = Q(0)
                for k in range(start, 2 * start):
                    s = Q(1, k + 2)
                    variance = s**2 / Q(k)**q
                    total += s**2 / variance * Q(1, 2*k)**(2*h)
                scaled = 2**(2*h) * total
                if q == 2*h - 2:
                    require(0 < scaled <= Q(1, start), h, j, q)
                elif q == 2*h - 1:
                    require(Q(1, 2) < scaled <= 1, h, j, q)
                else:
                    require(scaled == start, h, j, q)
                count["dyadic power blocks"] += 1
        for i in range(2*h, 25):
            require(2**(i*i) * Q(1, 2*(i+1))**(2*h) >= Q(1, 2)**(2*h), h, i)
            count["fast precision lower bounds"] += 1


def masking_tests(count):
    # At stage i control rows j <= i. Each row may have a finite initial
    # segment outside its bound. Precision spikes and very small scales
    # are kept as exact rationals, even when their product is tiny.
    def precision(j, i):
        if j % 2 == 0:
            return Q(i + 1)**(2*j - 5)
        if i % 3 == 0:
            return Q(2**((j + 1)*(i + 1)**2), 3)
        return Q(1, 5**(i + j))

    rows = 8
    cumulative = [Q(0)] * rows
    active = set()
    for i in range(28):
        indices = range(min(i + 1, rows))
        maximum = max(precision(j, i) for j in indices)
        envelope = Q(1, 3**(i*i + 1))
        cap = Q(1, 2**(i+1)) / (1 + maximum)
        active.add(cap < envelope / 4)
        s = min(cap, envelope / 4) / 2
        u = Q(1, 2*(i+1))
        # Extremes over the coefficient cube and both signs of the error.
        largest = sum(u**j for j in range(i+1))
        low = -s * u**(i+1)
        high = s * (largest + u**(i+1))
        require(0 < s < cap and 0 < high - low < envelope, "envelope", i)
        # Test one nonlinear pulse with derivative one at zero. Shrinking
        # its amplitude still respects the caps, even for a large quadratic
        # coefficient. The energy test below uses the larger scale s.
        curvature = (-1)**i * 2**(i*i + 1)
        amplitude = min(s, u**(i+1) / (8 * abs(curvature)))
        baseline = Q(i + 1, 7)
        for polynomial_value in (0, largest / 2, largest):
            t = amplitude * polynomial_value
            reading = baseline + t + curvature * t**2
            require(abs(reading - baseline - t) < amplitude * u**(i+1), "pulse", i)
            count["strict nonlinear pulse fits"] += 1
        for j in indices:
            w = precision(j, i)
            require(w * s**2 < Q(1, 4**(i+1)), "effective precision", j, i)
            cumulative[j] += w * (high - low)**2
            require(cumulative[j] < Q(16, 3 * 4**j), "tail energy", j, i)
            count["masked precision terms"] += 1
    require(active == {False, True}, "both caps should be active somewhere")


def menu_tests(count):
    # First component is the label. Two nuisance settings share label 0.
    means = [(0, (0, 0, 0)), (0, (1, 0, 0)), (1, (0, 1, 4)), (2, (2, 0, 8))]
    masses = {(0, 0, 0): 4, (0, 1, 0): 3, (0, -1, 1): 2,
              (1, 0, 0): 3, (-1, 0, 0): 4, (0, 0, -1): 1}
    denominator = sum(masses.values())
    expected = {1: [0, 7, 17], 2: [10, 10, 17]}
    for delta in (1, 2):
        best = []
        for n in (1, 2, 3):
            weights = Counter()
            for error, mass in masses.items():
                weights[error[:n]] += mass
            pairs = [(a[:n], b[:n]) for (i, a), (j, b) in combinations(means, 2)
                     if abs(i - j) >= delta]
            forbidden = {tuple(x - y for x, y in zip(a, b)) for a, b in pairs}
            centers = {vector[:n] for _, vector in means}
            optimum = 0
            for size in range(1, len(weights) + 1):
                for good in combinations(weights, size):
                    shifts = {a: {tuple(x + z for x, z in zip(a, e)) for e in good}
                              for a in centers}
                    disjoint = all(shifts[a].isdisjoint(shifts[b]) for a, b in pairs)
                    margin = min(max(abs(x - z + t) for x, z, t in zip(gap, e, f))
                                 for gap in forbidden for e, f in product(good, repeat=2))
                    require(disjoint == (margin > 0), "margin", delta, n, good)
                    if disjoint:
                        optimum = max(optimum, sum(weights[e] for e in good))
                    count["finite error subsets"] += 1
            best.append(optimum)
        print(f"Best retained masses at tolerance {delta} over three prefixes",
              " ".join(str(Q(m, denominator)) for m in best))
        require(best == sorted(best) and best[-1] == denominator, "menu", delta, best)
        require(best == expected[delta], "optimal retained mass", delta, best)


def main():
    count = Counter()
    polynomial_tests(count)
    projection_tests(count)
    threshold_tests(count)
    masking_tests(count)
    menu_tests(count)
    for name in sorted(count):
        print(name, count[name])
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
