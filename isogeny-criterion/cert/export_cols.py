import sys, numpy as np
pref=sys.argv[1]; out=sys.argv[2]
A=np.load(pref+'_A.npy'); n=len(A)
V=np.where(A==127, 255, A.astype(np.int16)+64).astype(np.uint8)   # good: a_p+64 in [44,84]; bad: 255
npad=(n+15)//16*16
M=np.full((25,npad),254,dtype=np.uint8); M[:,:n]=V.T
with open(out,'wb') as f:
    f.write(np.array([n,npad],dtype=np.int64).tobytes()); f.write(M.tobytes())
print(n,npad)
