"""Exact finite checks for the reducible cases. Run with ordinary Python 3.

A binary row is an integer with column 0 in its lowest bit. A matrix
is a tuple of such rows. These checks do not test arithmetic prime choice.
"""
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O so all assertions are checked.")


def bit(n, j):
    return (n >> j) & 1


def matrix(n, entry):
    return tuple(sum(entry(i, j) << j for j in range(n)) for i in range(n))


def transpose(A):
    return matrix(len(A), lambda i, j: bit(A[j], i))


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            j = row.bit_length() - 1
            if j not in pivots:
                pivots[j] = row
                break
            row ^= pivots[j]
    return len(pivots)


def nullity(A):
    return len(A) - rank(A)


def add(A, B):
    assert len(A) == len(B)
    return tuple(x ^ y for x, y in zip(A, B))


def blocks(X, B, L, Y):
    """The square matrix with block rows (X,B) and (L,Y)."""
    n = len(X)
    assert n == len(B) == len(L) == len(Y)
    return tuple(a | (b << n) for a, b in zip(X + L, B + Y))


def tournament(m):
    return matrix(2*m, lambda i, j: int(i < j or (i == j and i % 2 == 0)))


def diagonal(n, mask):
    return tuple((1 << i) & mask for i in range(n))


def test_blocks(H, k, C, D):
    """C tensor I + D tensor J plus the two-by-two diagonal blocks.

    The blocks on indices 0,...,k-1 equal H and those remaining vanish.
    """
    n = len(C)
    A = [diagonal(n, (1 << k)-1 if bit(H[i], j) else 0)
         for i, j in product(range(2), repeat=2)]
    return blocks(add(C, A[0]), add(D, A[1]), add(D, A[2]), add(C, A[3]))


I, J = (1, 2), (2, 1)
small = tuple(product(range(4), repeat=2))
GL = tuple(A for A in small if rank(A) == 2)


def mul2(A, B):
    return tuple((bit(row, 0)*B[0]) ^ (bit(row, 1)*B[1]) for row in A)


def conjugate(P, H):
    return mul2(mul2(P, H), inverse[P])


inverse = {P: next(Q for Q in GL if mul2(P, Q) == I) for P in GL}
orbit = {H: {conjugate(P, H) for P in GL} for H in small}


def trace(A):
    return bit(A[0], 0) ^ bit(A[1], 1)


def local_tests():
    r = 8
    zero = (0,)*r
    choices = ((zero, diagonal(r, (1 << r)-1)), (tournament(r//2),))
    pairs, exceptional = set(), set()
    compared = 0
    for H, K in product(small, repeat=2):
        t = trace(H)
        if trace(K) != t:
            continue
        compared += 1
        if K not in orbit[H]:
            assert any(abs(nullity(test_blocks(H, r, C, zero)) -
                           nullity(test_blocks(K, r, C, zero))) >= r
                       for C in choices[t])
            continue
        pairs.add((H, K))
        if add(K, J) not in orbit[add(H, J)]:
            continue
        if K in (H, conjugate(J, H)):
            continue
        assert t == 1 and bit(H[0], 1) != bit(H[1], 0)
        assert add(H, I) in (K, conjugate(J, K))
        exceptional.add((H, K))
    assert len(exceptional) == 8
    print("Pairs of equal trace, similar pairs, quadratic exceptions:",
          compared, len(pairs), len(exceptional))
    return pairs, exceptional


def joint_tests(pairs):
    """All binary subspaces of ordered pairs with pointwise similarity."""
    common = exceptional = quadratic = 0
    start = frozenset([((0, 0), (0, 0))])
    seen, queue = {start}, [start]
    while queue:
        V = queue.pop()
        matches = [P for P in GL if all(conjugate(P, H) == K for H, K in V)]
        if all(K in (H, conjugate(J, H)) for H, K in V):
            assert I in matches or J in matches
            quadratic += 1
        if matches:
            common += 1
        else:
            # After aligning K, it differs by trace times identity. A
            # simultaneous basis change and independent scalar shifts
            # of two trace-one elements must realize the two test blocks.
            assert any(all(conjugate(P, K) == (add(H, I) if trace(H) else H)
                           for H, K in V) for P in GL)
            target = {(1, 0), (3, 0)}
            assert any(target <= {add(conjugate(P, H), scalar)
                                  for H, K in V for scalar in ((0, 0), I)}
                       for P in GL)
            exceptional += 1
        for H, K in pairs - V:
            coset = frozenset((add(H, A), add(K, B)) for A, B in V)
            if coset <= pairs:
                W = V | coset
                if W not in seen:
                    seen.add(W)
                    queue.append(W)
    print("Pointwise similar subspaces, common conjugacy, exceptional,",
          "common by I or J:", len(seen), common, exceptional, quadratic)


def pairing(m, reverse):
    """Pair the final m coordinates with W or U.

    Pair sums vanish on U and give invertible successive differences
    on W. Sums across boundaries, ending with the final single bit,
    vanish on W and give invertible successive differences on U.
    """
    rows = [0]*(3*m)
    for i in range(m):
        z = 2*m+i
        for j in (2*i+reverse, 2*i+1+reverse):
            if j < 2*m:
                rows[z] |= 1 << j
                rows[j] |= 1 << z
    return tuple(rows)


def large_tests(exceptions):
    count = 0
    for m in range(1, 41):
        r = 2*m
        C = tournament(m)
        assert add(C, transpose(C)) == tuple((1 << r)-1-(1 << i) for i in range(r))
        D = tuple((1 << i) if (i//2) % 2 == 0 else 0 for i in range(r))
        zero = (0,)*r
        X = add(C, diagonal(r, (1 << r)-1))
        assert nullity(X) == nullity(C) == m
        assert nullity(blocks(X, D, zero, C)) == 2*m
        assert nullity(blocks(C, D, zero, X)) <= m+1
        # Check the actual untransformed matrices, for all exceptional
        # ordered pairs and both signs of the desired difference.
        P = (1, 3)  # columns (1,1) and (0,1)
        n = 3*m
        X = X + (0,)*m
        mask = (1 << r)-1
        for H, K in exceptions:
            T = conjugate(P, H)
            assert T[1] == 2*(1-bit(T[0], 0))
            for rev in (0, 1):
                D = add(pairing(m, rev), diagonal(n, mask*bit(T[0], 1)))
                A = add(add(X, D), diagonal(n, mask*bit(T[0], 0)))
                assert D == transpose(D)
                assert add(A, transpose(A)) == add(C, transpose(C)) + (0,)*m
                p = nullity(test_blocks(H, r, A, D))
                q = nullity(test_blocks(K, r, A, D))
                assert (1-2*rev)*(p-q) >= 2*m-1
                count += 1
    print("Alternating tests through m = 40. Signed 3m-block tests:", count)


def diagonal_tests():
    # Only the original diagonal affects these two rank-one corrections.
    count = 0
    for n in range(1, 9):
        for k in range(n+1):
            groups = ((1 << k)-1, (1 << n)-(1 << k))
            for u, w in product(range(1 << n), range(4)):
                v = [mask & (u ^ (-bit(w, j))) for j, mask in enumerate(groups)]
                correction = tuple((bit(v[0], i)*v[0]) ^ (bit(v[1], i)*v[1])
                                   for i in range(n))
                assert rank(correction) <= 2
                assert all((bit(u, i) ^ bit(row, i)) == bit(w, int(i >= k))
                           for i, row in enumerate(correction))
                count += 1
    print("Prescribed group-diagonal corrections:", count)


def mixed_nullity(X, XT, L, LT, B):
    """Rows ordered as split, inert, split, after eliminating inert pivots."""
    r, h = len(X), len(L)
    top = tuple(x << (r+h) for x in XT + L)
    bottom = tuple(x | (l << r) | (b << (r+h)) for x, l, b in zip(X, LT, B))
    return nullity(top + bottom)


def upper_tests():
    # Enumerate X, L, B in the upper-bound comparison. Include all B
    # for r <= 2, and all symmetric B at r = 3 with h = 0.
    count = 0
    for r in (1, 2, 3):
        matrices = tuple(product(range(1 << r), repeat=r))
        forms = matrices if r < 3 else [B for B in matrices if B == transpose(B)]
        for h in (range(3) if r < 3 else [0]):
            for L in product(range(1 << r), repeat=h):
                LT = tuple(sum(bit(row, i) << j for j, row in enumerate(L))
                           for i in range(r))
                for X in matrices:
                    XT = transpose(X)
                    d = nullity(X)
                    bound = min(d+h, 2*(r-d))
                    assert 3*bound <= 2*(r+h)
                    for B in forms:
                        p = mixed_nullity(X, XT, L, LT, B)
                        q = mixed_nullity(XT, X, L, LT, B)
                        assert abs(p-q) <= bound
                        count += 1
    print("Upper-bound comparisons:", count)


if __name__ == "__main__":
    pairs, exceptions = local_tests()
    joint_tests(pairs)
    large_tests(exceptions)
    diagonal_tests()
    upper_tests()
