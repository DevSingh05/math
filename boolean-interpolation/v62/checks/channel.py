"""Exact finite checks for the selector rank comparison. Standard library only."""

from fractions import Fraction
from itertools import accumulate, combinations_with_replacement, permutations, product
from math import comb


def check(condition, label, *case):
    if not condition:
        raise ArithmeticError(label, case)


def subspaces(m):
    """List the vectors of each subspace of F_2^m, once per subspace."""
    if m == 0:
        yield (0,)
        return
    top = 1 << (m - 1)
    for space in subspaces(m - 1):
        yield space
        # An extension is determined by one coset in the upper half.
        for x in range(top):
            if x == min(x ^ v for v in space):
                yield space + tuple(top + (x ^ v) for v in space)


def orbit_check(b):
    """GL(b,2) x GL(2,2) acts by row and column additions on b-by-2 arrays."""
    m = 2 * b
    spaces = {sum(1 << x for x in u): u for u in subspaces(m)}
    check(len(spaces) == {1: 5, 2: 67, 3: 2825}[b], "space count", m)
    # The generator tables map vectors to their bits in a subspace mask.
    moves = []
    for i, j in permutations(range(b), 2):
        moves.append([1 << (x ^ (((x >> (2*i)) & 3) << (2*j)))
                      for x in range(1 << m)])
    for i, j in permutations(range(2), 2):
        moves.append([1 << (x ^ sum(((x >> (2*r+i)) & 1) << (2*r+j)
                                    for r in range(b)))
                      for x in range(1 << m)])

    seen = set()
    count = 0
    for seed in spaces:
        if seed in seen:
            continue
        orbit = [seed]
        seen.add(seed)
        for u in orbit:  # Including all newly reached subspaces.
            for move in moves:
                v = sum(move[x] for x in spaces[u])
                if v not in seen:
                    seen.add(v)
                    orbit.append(v)
        q = len(spaces[seed]).bit_length() - 1
        check(len(orbit) > 1 or q in (0, m), "invariant space", m, seed)
        # The uniform group element gives the uniform orbit law. A mask
        # intersection has 2^dimension bits set, including the zero vector.
        for e, vectors in spaces.items():
            s = sum((u & e).bit_count().bit_length() - 1 for u in orbit)
            r = len(vectors).bit_length() - 1
            check(m*s <= len(orbit)*q*r, "orbit inequality", m, seed, e)
        count += 1
    print(f"m={m}  {len(spaces)} subspaces, {count} orbits, {len(spaces)**2} ordered pairs")


def echelon(rows):
    """Binary elimination, with the earliest column as the least significant bit."""
    pivots = {}
    for row in rows:
        while row:
            bit = row & -row
            if bit not in pivots:
                pivots[bit] = row
                break
            row ^= pivots[bit]
    return pivots


def profile(rows, degrees):
    """Rank on each column prefix of total degree -1, 0, ..., max(degrees)."""
    gains = [0] * (degrees[-1] + 2)
    for bit in echelon(rows):
        gains[degrees[bit.bit_length() - 1] + 1] += 1
    return tuple(accumulate(gains))


def concave(ranks, bits):
    """Check decreasing increments per scalar monomial, using integer products."""
    gains = [y - x for x, y in zip(ranks, ranks[1:])]
    return all(gains[i-1]*comb(bits, i) >= gains[i]*comb(bits, i-1)
               for i in range(1, bits+1))


def mean_rank(coeffs, p):
    """Unnormalized expected rank, with rank sums grouped by retained size."""
    size = len(coeffs) - 1
    return sum(c * p**i * (1-p)**(size-i) for i, c in enumerate(coeffs))


def scalar_check(t):
    """Compute rank sums and span probabilities independently by enumeration."""
    size = 1 << t
    mon = sorted(range(size), key=int.bit_count)
    degrees = [u.bit_count() for u in mon]
    ev = [sum(1 << i for i, u in enumerate(mon) if x & u == u) for x in range(size)]
    ranks = [[0] * (size+1) for _ in range(t+2)]
    spans = [[0] * size for _ in range(t+2)]
    for mask in range(0, 1 << size, 2):
        # Origin absent, then present. A zero rank gain means it was spanned.
        rows = [ev[x] for x in range(1, size) if (mask >> x) & 1]
        before = profile(rows, degrees)
        after = profile(rows + [ev[0]], degrees)
        s = len(rows)
        for i, (old, new) in enumerate(zip(before, after)):
            ranks[i][s] += old
            ranks[i][s+1] += new
            spans[i][s] += (old == new)

    for i, (sums, hits) in enumerate(zip(ranks, spans)):
        # Bernstein coefficients of normalized rank F and span probability a.
        f = [Fraction(v, size*comb(size, s)) for s, v in enumerate(sums)]
        a = [Fraction(v, comb(size-1, s)) for s, v in enumerate(hits)]
        check(a == sorted(a) and all(size*(f[s+1]-f[s]) == 1-a[s] for s in range(size)),
              "rank derivative", t, i-1)
        # Integrate a(1-a) in the unnormalized basis p^s (1-p)^(size-1-s).
        integral = sum(Fraction(v * (comb(size-1, j)-w),
                                (2*size-1) * comb(2*size-2, s+j))
                       for s, v in enumerate(hits) for j, w in enumerate(hits))
        sigma = f[-1]
        delta = Fraction(comb(t, i), size)
        # Since 0 <= F' <= 1, min(p,sigma)-F(p) peaks at p=sigma.
        gap = sigma - mean_rank(sums, sigma) / size
        check(0 <= gap <= 2*integral <= 4*delta, "scalar bound", t, i-1)
    print(f"t={t}  {1 << size} retained sets, scalar bound at every retention probability")
    return ranks


# Local labels 0,1,2,3,4 give the zero space, three lines and the full dual.
FORMS = ((), (1,), (2,), (3,), (1, 2))


def patterns(n):
    """Group the site patterns into orbits for n=1,2."""
    # Every permutation of the nonzero vectors is linear in these dimensions.
    seen = set()
    for p in product(range(5), repeat=1 << n):
        if p in seen:
            continue
        orbit = {tuple((0, *h, 4)[p[x]] for x in (0, *g))
                 for g in permutations(range(1, 1 << n))
                 for h in permutations((1, 2, 3))}
        seen.update(orbit)
        yield sorted(orbit)


def slice_rows(pattern, base, lifts):
    """Original rows and one filtered basis, lifted to each selector value."""
    raw = [sum(1 << i for i, (u, c) in enumerate(base) if x & u == u and form & c)
           for x, label in enumerate(pattern) for form in FORMS[label]]
    degrees = [u.bit_count() for u, _ in base]
    groups = [[] for _ in range(degrees[-1]+1)]
    for bit, row in echelon(raw).items():
        k = degrees[bit.bit_length()-1]
        groups[k].append(row)
    check(sum(map(len, groups)) == len(raw), "base rank", pattern)
    ranks = [0]
    for k, group in enumerate(groups):
        mask = (1 << sum(d <= k for d in degrees)) - 1
        rank = len(echelon(r & mask for r in raw))
        check(rank - ranks[-1] == len(group), "base rank increment", pattern, k)
        ranks.append(rank)
    check(concave(ranks, degrees[-1]), "base concavity", pattern)
    return [tuple(tuple(lift[r] for r in part) for part in [raw, *groups])
            for lift in lifts]


def filtration_check(n, t, scalar):
    """All rotated tests, with simultaneous changes of basis and selector symmetries."""
    size = 1 << t
    base = [(u, c) for u in sorted(range(1 << n), key=int.bit_count) for c in (1, 2)]
    # Each column is a base monomial in one component times a selector monomial.
    cols = sorted((u.bit_count()+v.bit_count(), u.bit_count(), b, v)
                  for b, (u, _) in enumerate(base) for v in range(size))
    degrees = [d for d, k, b, v in cols]
    lifts = [[sum(1 << i for i, (_, _, b, v) in enumerate(cols)
                  if (row >> b) & 1 and y & v == v)
              for row in range(1 << len(base))] for y in range(size)]
    masks = [sum(1 << i for i, col in enumerate(cols) if col[1] == k)
             for k in range(n+1)]
    levels = range(n+t+2)  # index i represents total degree i-1
    pairs = [(j, d) for d in levels for j in range(d)]
    late = []
    for cut in range(n):
        # Count the new late columns independently by the binomial convolution.
        increments = [2 * sum(comb(n,k)*comb(t,d-k) for k in range(cut+1, n+1) if d >= k)
                      for d in range(n+t+1)]
        late.append(list(accumulate(increments, initial=0)))
    cases = total = 0
    for orbit in patterns(n):
        table = [slice_rows(p, base, lifts) for p in orbit]
        q = list(map(len, table[0][0][1:]))
        check(all(list(map(len, rows[0][1:])) == q for rows in table), "rotated ranks", orbit[0])
        sums = [[0 for _ in levels] for k in range(n+1)]
        weight = 0
        # Fix the origin by one common rotation. For t <= 2 all permutations
        # of the remaining selector values are linear. Restore multiplicities.
        for others in combinations_with_replacement(range(len(orbit)), size-1):
            mult = len(set(permutations(others)))
            slices = [table[r][y] for y, r in enumerate((0, *others))]
            raw, *groups = [sum(part, ()) for part in zip(*slices)]
            full = profile(raw, degrees)
            check(concave(full, n+t), "combined concavity", n, t, orbit[0], others)
            check(full == profile(sum(groups, ()), degrees),
                  "filtered basis", n, t, orbit[0], others)
            diag = [profile((r & mask for r in group), degrees)
                    for mask, group in zip(masks, groups)]
            for k, ranks in enumerate(diag):
                for i in levels:
                    sums[k][i] += mult * ranks[i]
            for cut in range(n):
                mask = sum(masks[:cut+1])
                rows = sum(groups[:cut+1], ())
                early = profile((r & mask for r in rows), degrees)
                tail = sum(groups[cut+1:], ())
                check(all(r & mask == 0 for r in tail), "lower left block", n, t, cut)
                last = profile(tail, degrees)
                for i in levels:
                    check(sum(r[i] for r in diag[:cut+1]) <= early[i] and
                          sum(r[i] for r in diag[cut+1:]) <= last[i] and
                          early[i]+last[i] <= full[i] <= len(rows)+last[i],
                          "triangular ranks", n, t, orbit[0], others, cut, i)
                for j, d in pairs:
                    extra = late[cut][d] - late[cut][j]
                    check(last[d]-last[j] <= extra and
                          full[d]-full[j] <= len(rows)-early[j]+extra,
                          "band increase", n, t, orbit[0], others, cut, j, d)
            cases += 1
            weight += mult
        check(weight == len(orbit)**(size-1), "rotation count", n, t, orbit[0])
        total += len(orbit)
        for k in range(n+1):
            m = 2*comb(n, k)
            p = Fraction(q[k], m)
            for i in levels:
                ell = max(-1, min(t, i-1-k))
                bound = m * mean_rank(scalar[ell+1], p)
                check(sums[k][i] >= weight*bound, "diagonal expectation", n, t, orbit[0], k, i)
    check(total == 5**(1 << n), "test count", n, t)
    print(f"n={n}, t={t}  {total} base tests, {cases} weighted rotation cases")


if __name__ == "__main__":
    for b in (1, 2, 3):
        orbit_check(b)
    for t in (1, 2, 3, 4):
        scalar = scalar_check(t)
        if t <= 2:
            for n in (1, 2):
                filtration_check(n, t, scalar)
