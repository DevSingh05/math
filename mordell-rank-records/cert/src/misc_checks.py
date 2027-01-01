#!/usr/bin/env python3
# Checks 4 and 6 of the paper (standard library only).  Run from the cert/ directory.
#   4: scan value >= exact value at the same Delta for every curve written out by the first scan
#      (r8/s1_deep15.txt is produced by:  ./bin/mordell deep 1.5 -100 r8/s1_all.txt /dev/null r8/s1_deep15.txt)
#   6: isogenous pairs k, -27k inside the census receive the same bounds
scan = {int(l.split()[0]): float(l.split()[1]) for l in open('r8/s1_all.txt')}
lo = 9.0; hi = -9.0
for l in open('r8/s1_deep15.txt'):
    k, ln, b = l.split(); d = scan[int(k)] - float(b); lo = min(lo, d); hi = max(hi, d)
print("check 4: %d curves, scan - exact at Delta = 1.5 lies in [%.2e, %.3f]" % (len(scan), lo, hi))
B2 = {int(l.split()[0]): l.split()[2] for l in open('r8/s2_all.txt')}
B3 = {int(l.split()[0]): l.split()[2] for l in open('r8/s3_all.txt')}
census = [int(l.split()[0]) for l in open('r8/census_rank_ge7.txt') if not l.startswith('#')]
S = set(census)
def norm(k):
    for p in (2, 3):
        while k % p ** 6 == 0: k //= p ** 6
    return k
pairs = sorted((k, norm(-27 * k)) for k in census if norm(-27 * k) in S and abs(k) < abs(norm(-27 * k)))
for a, b in pairs:
    assert B2[a] == B2[b] and B3[a] == B3[b]
    print("check 6: k = %d and -27k = %d : B(2.0) = %s = %s, B(2.5) = %s = %s" % (a, b, B2[a], B2[b], B3[a], B3[b]))
print("check 6: %d isogenous pairs, all with identical printed bounds" % len(pairs))
