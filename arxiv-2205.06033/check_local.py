"""Independent comparison of the composite classification to exact residue sets."""
from math import gcd
from check_composite import residues


def predicted(d, a, q, e):
    if d == 2:
        if a == 1:
            return q != 2 or e < 2
        if q == 2:
            return e < 3
        return q % 8 not in (5,7) or e < 2
    if q == 2 and d == 4:
        return e < (3 if a == 2 else 4)
    if q == 2 and d == 8:
        return not (1 <= a <= 6 and e >= 5)
    return True


def check():
    count = 0
    for d in range(1, 17):
        for a in range(d+1):
            for q in (2,3,5,7,11,13,17,19,23,29,31):
                m, e = q, 1
                while m <= 128:
                    possible, _ = residues(d, a, q, m)
                    required = set(range(0, m, gcd(m,a+1)))
                    assert (required <= possible) == predicted(d,a,q,e), (d,a,m)
                    count += 1
                    m *= q
                    e += 1
    print(f"{count} independent prime-power comparisons passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check()
