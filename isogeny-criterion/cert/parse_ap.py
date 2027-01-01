# Parse the a_p lists (data only; read with python -I). Output numpy arrays.
import sys, os, glob, numpy as np
d = sys.argv[1]; out = sys.argv[2]
P = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
files = sorted(glob.glob(os.path.join(d,'aplist.*')), key=lambda f:int(f.split('.')[-1].split('-')[0]))
Ns=[]; labs=[]; rows=[]
for f in files:
    with open(f) as fh:
        for line in fh:
            t = line.split()
            if not t: continue
            N = int(t[0]); cl = t[1]; ap = t[2:2+25]
            assert len(ap)==25, line
            r=[]
            for i,a in enumerate(ap):
                if a in '+-':
                    assert N % P[i]==0, line
                    r.append(127)
                else:
                    assert N % P[i]!=0, line
                    v=int(a); assert abs(v)<=2*P[i]**0.5+1e-9, line
                    r.append(v)
            Ns.append(N); labs.append(cl); rows.append(r)
Ns=np.array(Ns,dtype=np.int32); A=np.array(rows,dtype=np.int8)
np.save(out+'_N.npy',Ns); np.save(out+'_A.npy',A)
with open(out+'_labels.txt','w') as fh: fh.write('\n'.join(labs))
print('classes',len(Ns),'max N',Ns.max(),'distinct N',len(np.unique(Ns)))
