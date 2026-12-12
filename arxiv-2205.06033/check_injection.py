"""Exercise the multiplicity injection independently on small parameters."""
from itertools import product


def check(s, p, restricted, free):
    d = len(restricted)
    codes = (2*p)**len(free)
    threshold = 2*sum(restricted)*(p*codes)**d
    residues = {}
    for roots in product(range(p), repeat=d):
        residue = sum(a*x**d for a, x in zip(restricted, roots)) % p
        residues[residue] = roots
    assert len(residues) == p
    for target in range(threshold, threshold + p):
        images = set()
        for counts in product(range(4*p), repeat=len(free)):
            rest = target - sum(a*x for a, x in zip(free, counts))
            if rest <= 0 or rest % s:
                continue
            code = sum((x % (2*p))*(2*p)**i for i, x in enumerate(counts))
            packed = tuple(p*(x//(2*p)) for x in counts)
            powers = tuple((x+p*code)**d for x in residues[target % p])
            cost = sum(a*x for a, x in zip(free, packed))
            cost += sum(a*x for a, x in zip(restricted, powers))
            assert cost <= target and (target-cost) % p == 0
            image = (packed, powers, (target-cost)//p)
            assert image not in images
            images.add(image)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check(1, 3, [2,4], [])
    check(2, 5, [3,4,6], [7])
    check(1, 3, [2,4,5,7], [6,8])
    print("All three injection checks passed.")
