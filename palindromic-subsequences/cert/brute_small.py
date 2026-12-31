#!/usr/bin/env python3
# Plain enumeration of all binary words avoiding 000,111 (first letter 1) with the plain interval recurrence, n <= 24.
from lpslib import lps_dp
ref={int(l.split()[0]):int(l.split()[1]) for l in open("m_exact_1_83.txt")}
def words(n):
    def rec(w):
        if len(w)==n: yield w; return
        for c in "01":
            if len(w)>=2 and w[-1]==c and w[-2]==c: continue
            yield from rec(w+c)
    yield from rec("1")
for n in range(1,25):
    best=min(lps_dp(w) for w in words(n)); assert best==ref[n],(n,best,ref[n]); print(n,best)
print("plain enumeration agrees with m_exact_1_83.txt for n<=24")
