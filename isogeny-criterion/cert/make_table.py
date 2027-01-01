#!/usr/bin/env python3
# Build the tables of worked examples from the exhaustive pair comparison (data/keep13.bin, data/allpairs_out.txt).
import sys, math, numpy as np
from bounds import pair_bound
P = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
D = sys.argv[1]   # directory holding ap_N.npy, ap_A.npy, ap_labels.txt, keep13.bin
K = np.fromfile(D+'/keep13.bin', dtype=np.int32).reshape(-1,3)
Ns = np.load(D+'/ap_N.npy'); A = np.load(D+'/ap_A.npy'); labs = open(D+'/ap_labels.txt').read().split('\n')
CMD = {1:lambda p:p%4==3, 2:lambda p:p%8 in (5,7), 3:lambda p:p%3==2, 7:lambda p:p%7 in (3,5,6), 11:lambda p:pow(p,5,11)==10,
       19:lambda p:pow(p,9,19)==18, 43:lambda p:pow(p,21,43)==42, 67:lambda p:pow(p,33,67)==66, 163:lambda p:pow(p,81,163)==162}
def cm(i):
    for d,inert in CMD.items():
        idx=[k for k,p in enumerate(P) if p not in (2,d) and inert(p) and A[i][k]!=127]
        if len(idx)>=5 and all(A[i][k]==0 for k in idx): return d
    return 0
extra = {(193600,484128):109, (264992,341056):101}
PRIMES = [q for q in range(2, 200) if all(q % d for d in range(2, int(q**0.5)+1))]
   # computed by point counting (firstdiff_pair.py)
rows=[]
for i,j,t in K[K[:,2]>=19]:
    N1,N2=int(Ns[i]),int(Ns[j])
    pstar = P[t] if t<25 else extra[(N1,N2)]
    ncommon = sum(1 for q in PRIMES if q < pstar and (N1*N2) % q != 0)   # all good primes below pstar
    rows.append((pstar,N1,labs[i],N2,labs[j],ncommon,cm(i),cm(j)))
rows.sort(key=lambda r:(-r[0],r[1],r[3]))
def line(r):
    Z,lam,x = pair_bound(r[1],r[3])
    cmtxt = lambda d: "CM(-%d)"%d if d else "no CM"
    return "| %d%s | %d%s | %s / %s | %d | %d | %d | %d |"%(r[1],r[2],r[3],r[4],cmtxt(r[6]),cmtxt(r[7]),r[0],r[5],math.ceil(Z*Z),math.ceil(x))
hdr = "| class 1 | class 2 | CM | least good p with a_p differing | good primes below it | Theorem 1.4 bound (log D)^2 (rounded up) | pair-specific certified bound (rounded up) |\n|---|---|---|---|---|---|---|"
print("### Record pairs (all pairs with least distinguishing prime >= 89)\n"); print(hdr)
for r in rows:
    if r[0]>=89: print(line(r))
print("\n### Record pairs with neither curve CM (top 12)\n"); print(hdr)
c=0
for r in rows:
    if r[6]==0 and r[7]==0:
        print(line(r)); c+=1
        if c==12: break
print("\n### Small conductors\n"); print("| N | N' | Theorem 1.4 bound (log D)^2 (rounded up) | pair-specific certified bound (rounded up) |\n|---|---|---|---|")
for N1,N2 in [(11,14),(11,15),(14,15),(26,26),(37,37),(389,433),(5077,5077),(234446,234446),(499993,499998)]:
    Z,lam,x = pair_bound(N1,N2); print("| %d | %d | %d | %d |"%(N1,N2,math.ceil(Z*Z),math.ceil(x)))
