"""Exact modular checks used in the discussion of Questions 11 and 12."""
from math import gcd


def residues(m, weights, degree):
    powers = {pow(x, degree, m) for x in range(m)}
    sums = {0}
    for weight in weights:
        sums = {(s + weight * x) % m for s in sums for x in powers}
    return sums


def good(s, L, restricted, degree):
    free = set(range(s + 1, s + L + 1)) - set(restricted)
    assert free
    g = gcd(*free)
    possible = residues(g, restricted, degree)
    return set(range(0, g, gcd(s, g))) <= possible


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    pairs = {(x,y) for x in range(11) for y in range(11) if (x*x+2*y*y)%11 == 0}
    assert pairs == {((sign*3*y)%11,y) for sign in (-1,1) for y in range(11)}
    assert len(pairs) == 21 and 21*3*10 > 11*4*13
    assert 5 not in residues(25, [26, 27], 2)
    assert 10 not in residues(16, [17, 18, 19], 2)
    assert 40 not in residues(64, [1, 2, 3], 2)
    assert len(residues(8, [1, 2, 3], 2)) == 8
    assert set(range(0, 32, 4)) <= residues(32, [1, 2, 3], 2)
    for s in range(1, 201):
        for j in range(1, 5):
            v = set(range(s+1, s+5)) - {s+j}
            predicted = not ((j == 1 and (s+1) % 16 == 0) or
                             (j == 4 and (s+4) % 64 == 0))
            assert good(s, 4, v, 2) == predicted, (s, j)
    print("Modular base cases and all 800 checks of the ternary classification passed.")


if __name__ == "__main__":
    main()
