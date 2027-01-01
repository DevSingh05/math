#!/usr/bin/env python3
# Write all pairs of classes whose least distinguishing good prime is >= 71 as text.
# usage: python export_records.py DATA_DIR > record_pairs.txt
import sys, numpy as np
P = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
D = sys.argv[1]
K = np.fromfile(D+'/keep13.bin', dtype=np.int32).reshape(-1,3)
Ns = np.load(D+'/ap_N.npy'); A = np.load(D+'/ap_A.npy'); labs = open(D+'/ap_labels.txt').read().split('\n')
extra = {(193600,484128):109, (264992,341056):101}   # from firstdiff_pair.py
PRIMES = [q for q in range(2, 200) if all(q % d for d in range(2, int(q**0.5)+1))]
rows = []
for i,j,t in K[K[:,2] >= 19]:
    N1, N2 = int(Ns[i]), int(Ns[j])
    p = P[t] if t < 25 else extra[(N1,N2)]
    nc = sum(1 for q in PRIMES if q < p and (N1*N2) % q != 0)   # all good primes below p, also those above 100
    rows.append((-p, N1, labs[i], N2, labs[j], nc))
rows.sort()
print("# class1 class2 least_good_prime_with_different_traces number_of_good_primes_below_it")
for r in rows: print("%d%s %d%s %d %d" % (r[1], r[2], r[3], r[4], -r[0], r[5]))
