"""Exact law for small ranges of the first square-lattice excursion."""
from fractions import Fraction
from itertools import combinations
from sys import argv

START = (1, 0)
ORIGIN = (0, 0)


def neighbors(site):
    x, y = site
    return ((x-1, y), (x+1, y), (x, y-1), (x, y+1))


def hit_probability(points):
    # Solve (4I - adjacency) h = number of edges to the origin.
    # The same solve works for disconnected sets and gives zero on components
    # without an exit to the origin.
    n = len(points)
    matrix = []
    for p in points:
        row = [Fraction(4 * (q == p) - (q in neighbors(p))) for q in points]
        row.append(Fraction(ORIGIN in neighbors(p)))
        matrix.append(row)
    for k in range(n):
        for j in range(k+1, n):
            multiplier = matrix[j][k] / matrix[k][k]
            if multiplier:
                for l in range(k+1, n+1):
                    matrix[j][l] -= multiplier * matrix[k][l]
    h = [Fraction(0)] * n
    for k in reversed(range(n)):
        row = matrix[k]
        h[k] = (row[-1] - sum(row[j]*h[j] for j in range(k+1, n))) / row[k]
    return h[points.index(START)]


def distribution(limit):
    level = {frozenset([START])}
    masses = {}
    for n in range(1, limit+1):
        total = 0
        following = set()
        for region in level:
            other = region - {START}
            strict_mass = sum(masses.get(frozenset(sub) | {START}, 0)
                              for k in range(n-1) for sub in combinations(other, k))
            mass = hit_probability(tuple(sorted(region))) - strict_mass
            assert mass > 0
            masses[region] = mass
            total += mass
            if n < limit:
                for p in region:
                    for q in neighbors(p):
                        if q != ORIGIN and q not in region:
                            following.add(region | {q})
        yield n, len(level), total
        level = following


if __name__ == "__main__":
    limit = int(argv[1]) if len(argv) > 1 else 6
    for n, regions, mass in distribution(limit):
        print(n, regions, mass, float(mass), flush=True)
