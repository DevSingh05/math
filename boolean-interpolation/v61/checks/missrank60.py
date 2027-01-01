"""Exact checks for rank on the points missed by earlier affine systems."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, prod


def rank(columns):
    pivots = {}
    for v in columns:
        while v:
            k = v.bit_length()
            if k not in pivots:
                pivots[k] = v
                break
            v ^= pivots[k]
    return len(pivots)


def rank_table(n, j):
    N = 1 << n
    columns = [sum(1 << m for m in range(N)
                   if m.bit_count() <= j and m & u == m) for u in range(N)]
    return [rank(columns[u] for u in range(N) if (S >> u) & 1) for S in range(1 << N)]


def systems(n, k):
    N = 1 << n
    result = Counter()
    good = Counter()
    full = (1 << N) - 1
    planes = [sum(1 << u for u in range(N)
                  if ((u & row).bit_count() & 1) == (row >> n)) for row in range(2*N)]
    for rows in product(range(2*N), repeat=k):
        S = full
        for row in rows:
            S &= planes[row]
        result[S] += 1
        if rank(row % N for row in rows) == k:
            good[S] += 1
    assert sum(result.values()) == (2*N)**k
    return result, good


def miss_counts(n, histograms):
    misses = Counter({(1 << (1 << n))-1: 1})
    for h in histograms:
        new = Counter()
        for D, r in misses.items():
            for S, s in h.items():
                new[D & ~S] += r*s
        misses = new
    return misses


def check(n=3):
    N = 1 << n
    full = (1 << N) - 1
    family = {k: systems(n, k) for k in range(1, n+1)}
    ranks = [rank_table(n, j) for j in range(n)]
    checks = 0
    for j in range(n):
        dual = ranks[n-j-1]
        table = ranks[j]
        for D in range(1 << N):
            U = D ^ full
            assert table[D] == table[full] - U.bit_count() + dual[U]
    print("Dual rank identities", n*(1 << N))
    for lengths in product(range(1, n+1), repeat=3):
        unc = miss_counts(n, [family[l][0] for l in lengths])
        good = miss_counts(n, [family[l][1] for l in lengths])
        for j, table in enumerate(ranks):
            # For payment t per miss, the deterministic-event supremum is
            # zero until t=expected_rank / expected_size and then affine.
            # The adaptive value is convex. Their difference is maximal
            # at the kink or an endpoint, and is zero at both endpoints.
            mass = sum(D.bit_count()*c for D, c in unc.items())
            rr = sum(table[D]*c for D, c in unc.items())
            reward = [D.bit_count()*rr-table[D]*mass for D in range(1 << N)]
            for bit in range(N):
                b = 1 << bit
                for D in range(1 << N):
                    if D & b:
                        reward[D] = max(reward[D], reward[D ^ b])
            gap = Q(sum(reward[D]*c for D, c in unc.items()), mass*N*sum(unc.values()))
            assert 0 <= gap <= Q((N-1)*comb(n-1, j), N*N)

            # Full-row-rank systems give uniform independent flats.
            dual_rate = Q(N-table[full], N)
            loss = prod(1 - Q(sum(comb(n-l,i) for i in range(min(n-l,n-j-1)+1)), N)/dual_rate
                        for l in lengths)
            p_miss = prod(1-Q(1,1 << l) for l in lengths)
            lower = p_miss - dual_rate * loss
            actual = Q(sum(table[D]*c for D, c in good.items()), N*sum(good.values()))
            assert actual >= lower >= p_miss * (1-dual_rate)
            checks += 1
    print("All-miss comparisons for every price on [0,1]", checks)
    print("Dual orbit product comparisons", checks)


def exp_bounds(x):
    # Alternating series at -x/64, then six squarings.
    t = y = Q(1)
    for i in range(1, 25):
        t = -t*Q(x, 64*i)
        y += t
    return (y-t)**64, y**64


def constants():
    # Machin's identity and alternating partial sums enclose phi(0).
    def arctan(x, k):
        return sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(k))
    pi_lo = 16*arctan(Q(1, 5), 8)-4*arctan(Q(1, 239), 9)
    pi_hi = 16*arctan(Q(1, 5), 9)-4*arctan(Q(1, 239), 8)
    phi0 = Q(".39894")
    assert 2*pi_hi*phi0**2 < 1 < 2*pi_lo*Q(".39895")**2
    assert phi0*exp_bounds(8)[0] > Q("0.000133")
    assert phi0*exp_bounds(32)[0]*Q(8,65) > Q("2.48e-8")**2
    assert exp_bounds(24)[0] > Q("3.77e-11")
    assert 1 - 23*exp_bounds(22)[1] > Q(".999")
    assert exp_bounds(Q(33,2))[1] < Q("1e-7")
    direct = Q("19.5")*Q(".000133")**2*Q("3.77e-11")*Q("2.48e-8")*Q(".999")/484
    assert direct > Q("6.65e-28")
    assert Q("6.65e-28")*Q(".244")/32 > Q("5e-30")
    print("Exponent gain above 6.65e-28, probability gain above 5e-30")
    ln2_lo = 2*sum(Q(1, (2*i+1)*3**(2*i+1)) for i in range(6))
    assert ln2_lo > Q(".6931")
    assert phi0*exp_bounds(32)[0]*Q(8, 65) > Q("6.218e-16")
    assert 1/(2*ln2_lo*Q(".49999998")*Q(".5")) < Q("2.886")
    assert Q("2.886")*(Q(".401")*Q("3.66e-8"))**2 < Q("6.218e-16")
    assert 1-exp_bounds(Q(277,16))[1] > Q(".999")
    cross = Q("43.5")*Q(".00205")*Q("3.66e-8")*Q(".000133")*Q("3.77e-11")*Q(".999")*16/277
    assert cross > Q("9.44e-25")
    assert Q("9.44e-25")*Q(".245")/32 > Q("7.2e-27")
    print("Zero-cost probability gain over edition 59 above 7.2e-27")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Verification needs assertions enabled.")
    constants()
    check()
