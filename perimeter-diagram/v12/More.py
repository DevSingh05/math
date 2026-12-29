"""Extra depths in the one- and two-chord comparison."""

import Two as test

S = test.S
test.counts = dict(outside=0, simple=0, pair=0, terminal=0)
test.max_depth = 0
start, end = S * 4232 // 10000, S * 424 // 1000
assert test.params(end)[2].lo > S * 527 // 1000
assert test.params(start)[3].hi < S * 541 // 1000
test.verify(start, end, S * 527 // 1000, S * 541 // 1000)
print(test.counts, "depth", test.max_depth)
