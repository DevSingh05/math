#!/usr/bin/env python3
# Check the compiled program ./allpairs against a slow reference on the first 3000 isogeny classes.
# usage: python check_allpairs.py DATA_DIR ./allpairs
import sys, subprocess, numpy as np
D, exe = sys.argv[1], sys.argv[2]
A = np.load(D + '/ap_A.npy')[:3000].astype(np.int16)
n = len(A); hist = np.zeros(26, dtype=np.int64)
for i in range(n-1):
    B = A[i+1:]; good = (B != 127) & (A[i] != 127); d = good & (B != A[i])
    f = np.where(d.any(axis=1), d.argmax(axis=1), 25)
    hist += np.bincount(f, minlength=26)
out = subprocess.run([exe, D + '/cols.bin', '13', '3', D + '/keep_test.bin', '3000'], capture_output=True, text=True).stdout
ch = [int(l.split()[2]) for l in out.splitlines() if l.startswith('hist')]
print('reference', hist.tolist()); print('allpairs ', ch); print('MATCH' if ch == hist.tolist() else 'MISMATCH')
sys.exit(0 if ch == hist.tolist() else 1)
