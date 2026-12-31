def lps(w):
    """Longest palindromic subsequence length = LCS(w, reverse(w)); bit-parallel LCS (Allison-Dix/Hyyro)."""
    n=len(w)
    if n==0: return 0
    y=w[::-1]; full=(1<<n)-1; M={'0':0,'1':0}
    for j,ch in enumerate(y): M[ch]|=1<<j
    V=full
    for ch in w:
        U=V&M[ch]
        V=((V+U)|(V-U))&full
    return n-bin(V).count("1")
def lps_dp(w):
    """plain O(n^2) interval DP, for cross-checking"""
    n=len(w)
    if n==0: return 0
    prev2=[0]*(n+1); prev=[1]*n
    for L in range(2,n+1):
        cur=[0]*(n-L+1)
        for i in range(n-L+1):
            j=i+L-1
            cur[i]= prev2[i+1]+2 if w[i]==w[j] else max(prev[i],prev[i+1])
        prev2,prev=prev,cur
    return prev[0]
if __name__=="__main__":
    import random
    for t in range(300):
        n=random.randint(1,60); w="".join(random.choice("01") for _ in range(n)); assert lps(w)==lps_dp(w),(w,lps(w),lps_dp(w))
    w="110"*5+"100"+"110"+"100"*5; print(lps(w),lps_dp(w))
    print("lps self-test ok")
