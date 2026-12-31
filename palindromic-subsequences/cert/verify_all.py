#!/usr/bin/env python3
"""Rerunnable checks for the results on Conjecture 15 of Muellner-Ryzhikov (palindromic subsequences of binary words
avoiding 000 and 111).  Pure Python, no dependencies.  Run:  python3 verify_all.py
The exhaustive searches behind the table m(1..83) are rerun separately by rerun_exhaustive.py (C programs bb, bbw)."""
import sys
from fractions import Fraction as Fr
from lpslib import lps, lps_dp
def valid(w): return set(w)<={"0","1"} and "000" not in w and "111" not in w
def W(m): a=4*m+1; return "110"*a+"100110"*m+"100"*a
def subseq(s,w):
    it=iter(w); return all(ch in it for ch in s)
# --- 1. table of exact minima and witnesses -------------------------------------------------------------------
m={}
for l in open("m_exact_1_83.txt"):
    a,b=l.split()[:2]; m[int(a)]=int(b)
assert sorted(m)==list(range(1,84))
for l in open("witness_1_83.txt"):
    n,mm,w=l.split()[:3]; n=int(n); mm=int(mm)
    assert len(w)==n and valid(w) and lps(w)==mm==lps_dp(w)==m[n]
print("1. witnesses: for every n<=83 a word of length n avoiding 000,111 with LPS = m(n)   [upper bounds m(n) <= table]")
H=[n for n in range(1,84) if 4*m[n]>=3*(n-2)]
print("   lengths n<=83 with 4*m(n) >= 3(n-2):",H)
assert H==list(range(1,36))+[37,38,39,41,42,43,45,46,47,50,51,53,54,55,58,59,62,63,67,71,75,83]
assert all(m[n+30]==m[n]+22 for n in range(2,54)) and all(15*m[n]>=11*n-21 for n in range(1,84))
print("   m(n+30)=m(n)+22 for 2<=n<=53; 15 m(n) >= 11n-21 for n<=83, equality exactly at",[n for n in range(1,84) if 15*m[n]==11*n-21])
# --- 2. explicit counterexample words for every length 36..1325 outside H ----------------------------------------
cnt=0; worst=None
for l in open("words_36_1325.txt"):
    n,L,pred,w=l.split(); n=int(n); L=int(L); pred=int(pred)
    assert len(w)==n and valid(w) and lps(w)==L==pred
    if n<=400: assert lps_dp(w)==L
    n0=n-30*((n-36)//30); assert pred==m[n0]+22*((n-36)//30)
    if n not in H:
        assert 4*L<3*(n-2), n; cnt+=1
    else: assert 4*L>=3*(n-2)
print(f"2. words_36_1325.txt: one word per length 36..1325, LPS = m(n0)+22k (n=n0+30k, 36<=n0<=65); {cnt} lengths outside H, all violate 4*LPS >= 3(n-2)")
# --- 3. the family W_m: explicit palindrome of length 22m+3 and prefix argument --------------------------------
for mm in range(1,61):
    x=W(mm); a=4*mm+1; n=len(x); assert n==30*mm+6 and valid(x) and x[::-1]=="".join("1" if c=="0" else "0" for c in x)
    u="010"+"110"*(2*mm+1)+"10110"*(mm-1); assert len(u)==11*mm+1
    s=u+"1"+u[::-1]; assert s==s[::-1] and len(s)==22*mm+3
    assert subseq(u,x[:3*a]) and x[3*a]=="1" and subseq(u[::-1],x[3*a+1:]) and subseq(s,x)
    assert lps(x)==22*mm+3
print("3. W_m, m<=60: explicit palindromic subsequence u 1 u^R of length 22m+3 (u = 010 (110)^(2m+1) (10110)^(m-1)); LPS(W_m)=22m+3 by DP")
# prefix argument for n >= 1297: n = 30m+6-j, 0<=j<=29, m>=44  =>  4(22m+3) < 3(n-2)
for n in range(1297,1297+3000):
    mm=-(-(n-6)//30); j=30*mm+6-n; assert 0<=j<=29 and mm>=44 and 4*(22*mm+3)<3*(n-2)
print("   arithmetic of the prefix argument checked for 1297 <= n < 4297 (it holds for all n >= 1297 since 3j <= 87 < 88 <= 2m)")
# --- 4. extended table (lengths 84..): upper bounds from the explicit words; lower bounds are the exhaustive runs in out/ --
mt={int(l.split()[0]):int(l.split()[1]) for l in open("m_table.txt")}
NF=max(mt); W_={int(l.split()[0]):l.split()[3] for l in open("words_36_1325.txt")}
assert sorted(mt)==list(range(1,NF+1)) and all(mt[n]==m[n] for n in m)
assert all(lps(W_[n])==mt[n] for n in range(84,NF+1))
assert all(mt[n+30]==mt[n]+22 for n in range(2,NF-29)) and all(15*mt[n]>=11*n-21 for n in mt)
print(f"4. m_table.txt (n<={NF}): for 84<=n<={NF} the listed value equals LPS(U_n); m(n+30)=m(n)+22 for 2<=n<={NF-30};",
      "15 m(n) = 11n-21 exactly at",[n for n in mt if 15*mt[n]==11*n-21])
print("ALL CHECKS PASSED")
