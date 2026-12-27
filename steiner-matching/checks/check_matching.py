"""Floating-point checks for Theorem 1.1. Requires Python 3 and NumPy.

These examples test the implementation and the stated sharp coefficient.
The general inequality and the equality classification use the written proof.
"""
from itertools import combinations, permutations
from math import sqrt

import numpy as np


KAPPA = 4 - 2 * sqrt(2 + sqrt(3))
PAIRS = tuple(combinations(range(4), 2))
TRIPLES = tuple(combinations(range(4), 3))


def norm(x):
    return np.linalg.norm(x, axis=-1)


def costs(points):
    """Return all terminal distances, the sum of Steiner lengths, and the matching cost."""
    distances = norm(points[:, :, None] - points[:, None, :])
    faces = np.zeros(len(points))
    for i, j, k in TRIPLES:
        a, b, c = np.sort(distances[:, [i, i, j], [j, k, k]], axis=1).T
        area2 = norm(np.cross(points[:, i] - points[:, j], points[:, i] - points[:, k]))
        small_angles = (a * a + b * b + c * c + 2 * sqrt(3) * area2) / 2
        faces += np.where(c * c >= a * a + b * b + a * b, a + b, np.sqrt(small_angles))
    matching = np.minimum.reduce([
        distances[:, 0, i] + distances[:, j, k]
        for i, j, k in ((1, 2, 3), (2, 1, 3), (3, 1, 2))
    ])
    return distances, faces, matching


def spatial(points):
    """Use the exterior dihedral angles. Input must have affine dimension three."""
    distances, faces, matching = costs(points)
    volume = np.zeros(len(points))
    for i, j in PAIRS:
        k, ell = sorted(set(range(4)) - {i, j})
        axis = points[:, j] - points[:, i]
        u = np.cross(axis, points[:, k] - points[:, i])
        v = np.cross(axis, points[:, ell] - points[:, i])
        angle = np.arctan2(norm(np.cross(u, v)), -(u * v).sum(axis=1))
        volume += distances[:, i, j] * angle / (2 * np.pi)
    ratio = (faces + KAPPA * matching) / (4 * volume)
    gap = (4 * volume - faces) / matching
    if not (np.isfinite(gap).all() and (ratio <= 1 + 1e-12).all()):
        raise AssertionError("Spatial check failed")
    return ratio, gap


def special_cases():
    # In the lower-dimensional cases, V_1 is known directly.
    p = np.array([[0., 0., 0.], [1., 0., 0.], [1., 1., 0.], [0., 1., 0.]])
    _, faces, matching = costs(p[np.array(list(permutations(range(4))))])
    np.testing.assert_allclose(matching, 2, rtol=1e-14)
    np.testing.assert_allclose((8 - faces) / matching, KAPPA, rtol=1e-13)
    if not np.all(faces + (KAPPA + 1e-6) * matching > 8):
        raise AssertionError("A larger coefficient should fail on the square")
    _, pairs, pair_match = costs(p[[0, 0, 1, 1]][None])
    np.testing.assert_allclose(pairs, 4, rtol=1e-14)
    np.testing.assert_array_equal(pair_match, [0])
    print(f"Square: all 24 labelings, kappa = {KAPPA:.12f}")
    print("Two coincident pairs: B = 4, M = 0, V_1 = 1")
    print("Negative control: kappa + 0.000001 fails on the square")
    regular = np.array([[[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]]], dtype=float)
    _, gap = spatial(regular)
    expected = 6 * np.arccos(-1/3) / np.pi - 2 * sqrt(3)
    np.testing.assert_allclose(gap, expected, rtol=1e-13)
    print(f"Regular tetrahedron: (4V_1 - B) / M = {gap[0]:.12f}")
    heights = 10. ** -np.arange(1, 7)
    lifted = np.repeat(p[None], len(heights), axis=0)
    lifted[:, 3, 2] = heights
    _, gap = spatial(lifted)
    # An independent check of the matching from the caption to Figure 1.
    np.testing.assert_allclose(costs(lifted)[2], 1 + np.sqrt(1 + heights**2), rtol=1e-14)
    if not (np.all(gap > KAPPA) and np.all(np.diff(gap) < 0) and gap[-1] - KAPPA < 1e-6):
        raise AssertionError("Unexpected behavior of lifted squares")
    for height, value in zip(heights, gap):
        print(f"Lift h = {height:g}: (4V_1 - B) / M = {value:.15f}")


def samples():
    rng = np.random.default_rng(1729)
    for mode in ("Gaussian", "Thin", "Two clusters"):
        largest = 0.
        smallest = np.inf
        for _ in range(10):
            points = rng.normal(size=(10000, 4, 3))
            if mode == "Thin":
                points *= np.exp(rng.uniform(-6, 0, (10000, 1, 3)))
            if mode == "Two clusters":
                points *= np.exp(rng.uniform(-9, -1, (10000, 1, 1)))
                points[:, 2:, 0] += 1
            ratio, gap = spatial(points)
            largest = max(largest, ratio.max())
            smallest = min(smallest, gap.min())
        print(f"{mode}, 100000 trials: max (B + kappa M) / (4V_1) = {largest:.10f}, "
              f"min (4V_1 - B) / M = {smallest:.10f}")


if __name__ == "__main__":
    special_cases()
    samples()
