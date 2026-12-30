"""Exact three-row counts conditioned on the complete 210-position clock."""
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
import json
import sys

if not __debug__:
    raise RuntimeError("Enable assertions for the verification.")

BASE = (3, 5, 7)
MULTIPLIERS = (1, 2, 3, 4, 5, 7, 10, 15)
LENGTH = 6


def tile(t):
    # Each 210-site block uses 35 fresh independent signs.
    block, local = divmod(t, 210)
    index, offset = divmod(local % 105, 3)
    return (block, index), (1, 1, -1)[offset] * (-1 if local >= 105 else 1)


def check(a, h):
    coeff = defaultdict(lambda: [0, 0, 0])
    for j, p in enumerate(BASE):
        for i in range(LENGTH):
            k, sign = tile(a + i*p*h)
            coeff[k][j] += sign
    counts = {(0,0,0): 1}
    for vector in coeff.values():
        updated = defaultdict(int)
        for row, count in counts.items():
            for sign in (1,-1):
                t = tuple(x+sign*y for x,y in zip(row,vector))
                updated[t] += count
        counts = updated
    denominator = 1 << len(coeff)
    assert sum(counts.values()) == denominator
    assert all(counts[tuple(-x for x in t)] == v for t,v in counts.items())
    for j in range(3):
        second = sum(v*t[j]**2 for t,v in counts.items())
        assert second == denominator * sum(v[j]**2 for v in coeff.values())
    split = sum(v for t,v in counts.items() if max(t)>=4 and min(t)<=-4)
    return [len(coeff),split,denominator,len(counts)]


if __name__ == '__main__':
    cases = {}
    for h in MULTIPLIERS:
        rows = [check(a,h) for a in range(210)]
        cases[h] = rows
        ps = [Fraction(s,n) for _,s,n,_ in rows]
        print("multiplier",h,"bits",min(t[0] for t in rows),max(t[0] for t in rows),
              "split probability",min(ps),max(ps),"at phase",ps.index(max(ps)))
    print(len(cases)*210,"conditional laws checked")
    if len(sys.argv)>1:
        Path(sys.argv[1]).write_text(json.dumps(cases))
