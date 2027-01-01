"""A ceiling with correlated choices within each slice. Run with python3 -IB."""
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions.")
sys.path.insert(0, str(Path(__file__).resolve().parent))
from listcap import S, E, exp, gauss, lo, r0, up, want, cost

# Here x, d, t are in thousandths. A signed price at x>=.6
# is at most -.999, even for the smallest allowed retention.
assert 600 * r0 * 8 >= 4760 * S
assert 320000 * gauss(476 * S // 100)[1] < 2 * lo
assert 17 * 160 < 28 * 100

def certify(wide):
    bottom, charge = (-40, 2) if wide else (-20, 1)
    tails = {}
    for d in range(320, bottom - 1, -2):
        bins = []
        prev = 0
        for x in range(600, 4001, 25):
            raw = 28 * E(-368 * x * S // 100000)
            # B(raw) decreases with raw. Round its value down.
            c = (S - E(-raw)) * S // raw
            b = 999 * gauss((x + d) * S // 1000)[0] // 1000
            assert prev <= c <= S
            bins.append((c - prev, b))
            prev = c
        tails[d] = bins

    def price(d, t):
        g = gauss((t - max(-320, d - 330)) * S // 1000)[0]
        g -= (2 * max(bottom, d) + charge) * S // 1000
        if g <= 0:
            return g
        return sum(c * min(g, b) for c, b in tails[d]) // S

    discount = exp(-320**2 * S // 2000000)[0]
    global_w = up(want(320) * S, discount)
    total = up(17 * global_w, 100)
    weights = []
    for d in range(320, bottom - 1, -2):
        need = want(-320 if d == bottom else d - 2)
        got = global_w * discount // S + sum(w * price(d, t) // S
                                             for w, t in weights)
        if got >= need:
            continue
        best = None
        for t in range(40, 5001, 10):
            g = price(d, t)
            if g <= 0:
                continue
            w = up((need - got) * S, g)
            c = up(w * cost(t), S)
            if best is None or c < best[0]:
                best = (c, w, t)
        assert best is not None
        c, w, t = best
        assert got + w * price(d, t) // S >= need
        total += c
        weights.append((w, t))

    pair = -4 * (S + r0) * 736 // 100 + 736**2 * S // 1280000
    extra = 10**17 * 392 * E(pair)
    total = (total if wide else up(3 * total, 4)) + extra
    print("Wide range" if wide else "Narrow range")
    print("Positive prefix weights", len(weights))
    print("Ceiling in millionths of 10^-17", up(total * 10**6, S))
    assert len(weights) == (172 if wide else 162)
    assert total < (4429 if wide else 3308) * S // 100

if __name__ == "__main__":
    certify(False)
    certify(True)
