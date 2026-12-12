"""Exact checks for the local classification of composite fillers in Question 12."""
from math import gcd


def residues(d, a, prime, modulus, extra=0):
    """Track all reachable residues and those with at least one unit term."""
    powers = {pow(x, d, modulus) for x in range(modulus)}
    all_sums = {0}
    primitive = set()
    for c in range(-a, d-a+1+extra):
        if c == 0:
            continue
        terms = {c*x % modulus for x in powers}
        new_primitive = {(v+t) % modulus for v in primitive for t in terms}
        new_primitive.update((v+t) % modulus for v in all_sums for t in terms if t % prime)
        all_sums = {(v+t) % modulus for v in all_sums for t in terms}
        primitive = new_primitive
    return all_sums, primitive


def check_two():
    for d, max_exp in [(2, 3), (4, 4), (8, 5)]:
        for a in range(d+1):
            failure = None
            for e in range(1, max_exp + 1):
                m = 2**e
                required = set(range(0, m, gcd(m, a+1)))
                possible, primitive = residues(d, a, 2, m)
                if not required <= possible:
                    failure = e
                    break
                if e == max_exp:
                    assert required <= primitive
            if d == 2:
                predicted = 2 if a == 1 else 3
            elif d == 4:
                predicted = 3 if a == 2 else 4
            else:
                predicted = 5 if 1 <= a <= 6 else None
            assert predicted == failure, (d,a,predicted,failure)
            print(f"d={d}, a={a}: first forbidden 2-adic exponent = {failure}")


def check_odd():
    for d, p, m in [(3, 3, 9), (9, 3, 27)]:
        for a in range(d+1):
            _, primitive = residues(d, a, p, m)
            assert len(primitive) == m
    print("All positions for d=3 modulo 9 and d=9 modulo 27 pass with a unit term.")


def check_question11():
    for d, limit in [(4, 16), (8, 32)]:
        for a in range(d+2):
            possible, primitive = residues(d, a, 2, limit, extra=1)
            required = set(range(0, limit, gcd(limit, a+1)))
            failure = (1 <= a <= 4) if d == 4 else (3 <= a <= 6)
            assert (required <= possible) == (not failure)
            small, _ = residues(d, a, 2, limit//2, extra=1)
            assert len(small) == limit//2
            if d == 4 and a in (0,5):
                assert set(range(limit))-primitive == {0, (2 if a == 0 else 14)}
                expanded, _ = residues(d, a, 2, 256, extra=1)
                assert len(expanded) == 256
            elif not failure:
                assert required <= primitive
    print("Question 11 checks passed, including both fourth-power endpoints modulo 256.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_two()
    check_odd()
    check_question11()
