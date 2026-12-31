#!/usr/bin/env python3
"""Referee test of Step 4 ("domination"): every instance of (C1)-(C3) at m >= 3 must have the same type
(rectangle, offsets, dx==1, dy==1, rectangle/offsets of q) as some instance at m = 2, with slack >= the least
slack of that type at m = 2; one-step instances must have slack depending on the type only.
Also: the minimal s-point above (i+1,j+1) is unique or absent, and far q's sit at rectangle corners."""
import sys
sys.argv = [sys.argv[0], sys.argv[1]] + ["1"]
import recheck as R
MAXM = 14
base = {}
for sid in "456": R.check(sid, 2, collect=base)
one = {}
for sid in "456": R.check(sid, 1, collect=one)
print("types at m=2:", len(base), " types at m=1:", len(one), " m=1 types missing at m=2:", len(set(one)-set(base)),
      " m=2 types missing at m=1:", len(set(base)-set(one)))
bad = 0
for m in range(3, MAXM+1):
    cur = {}
    for sid in "456": R.check(sid, m, collect=cur)
    new = [s for s in cur if s not in base]
    weaker = [s for s in cur if s in base and cur[s][0] < base[s][0]]
    local_var = [s for s in cur if s[0] in ("C1i", "C1j", "C2loc") and (cur[s][0] != cur[s][1] or (s in base and cur[s][0] != base[s][0]))]
    far_bad = [s for s in cur if s[0] == "C2far" and (s[-1], s[-2]) != (0, 0)]
    print(f"m={m}: types={len(cur)} new types={len(new)} not dominated={len(weaker)} one-step types with varying slack={len(local_var)} far q not at a corner={len(far_bad)}")
    bad += len(new)+len(weaker)+len(local_var)+len(far_bad)
    for s in (new+weaker)[:5]: print("   ", s, cur[s], base.get(s))
# uniqueness of the minimal s-point
for sid in "456":
    for m in (1, 2, 3, 5):
        S = R.Stair(sid, m); mx = 0
        for (i, j) in S.P:
            mx = max(mx, len(S.minimal_above(i+1, j+1)))
        assert mx <= 1, (sid, m, mx)
print("minimal s-point above (i+1,j+1) is always unique or absent (m=1,2,3,5)")
print("DOMINATION OK" if bad == 0 else "DOMINATION FAILS")
