"""Reuse the finite support inequalities at the six-arc transition.

Place this script beside Plan.json, Bounds.py and Two.py.
Run separately with assertions enabled.
"""

from pathlib import Path
import json

import Bounds as b
from Two import I, S, num


def main():
    b.t = I(4964719813027565407723510000, 4964719813027565407723520000)
    b.R = I(5017270964421987237859050000, 5017270964421987237859060000)
    b.B = (1 - b.t) / (1 - 2 * b.t)
    b.T = b.R / (1 - 2 * b.t)
    b.target = I(275497692299 * (S // 10**11))
    b.D = 32768
    b.counts.clear()
    b.trig.cache_clear()
    b.segment.cache_clear()
    data = json.loads(Path(__file__).with_name("Plan.json").read_text())
    rows = [b.check_record(w) for w in data["tests"]]
    U, V = data["u"], data["q"]
    assert U == [
        1047197550000,
        1184000000000,
        1187000000000,
        1487760000000,
        1487798986715,
    ]
    assert V == [0, 4000000000, 271250000000, 275200000000, 1322000000000]
    assert 3 * U[0] * (S // b.P) < b.PI.lo
    assert (3 * U[-1] - V[-1]) * (S // b.P) < b.PI.lo
    assert num(1) < 2 * b.R * b.trig(U[-1])[1]
    assert len(data["trees"]) == 16
    for i in range(4):
        for j in range(4):
            cell = U[i], U[i + 1], V[j], V[j + 1]
            tree = data["trees"][4 * i + j]
            if (i, j) == (1, 0):
                assert tree == -2
            elif (i, j) == (3, 2):
                assert tree == -3
            else:
                b.visit(cell, tree, rows)
    assert not b.counts["full"] and not b.counts["merger"]
    print("Verified", len(rows), "support bounds and", b.counts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
