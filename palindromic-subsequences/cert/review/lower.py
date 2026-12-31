#!/usr/bin/env python3
"""Referee check of the lower bound: u 1 u^R with u = 010 (110)^(2m+1) (10110)^(m-1) is a palindromic subsequence of W_m."""
def subseq(p,w):
    it=iter(w); return all(ch in it for ch in p)
bad=0
for m in range(1,81):
    a=4*m+1; x="110"*a+"100110"*m+"100"*a
    u="010"+"110"*(2*m+1)+"10110"*(m-1); p=u+"1"+u[::-1]
    # the specific embedding claimed: u inside A, centre = first letter of M, u^R after it
    good = len(u)==11*m+1 and len(p)==22*m+3 and p==p[::-1] and subseq(p,x) and subseq(u,x[:3*a]) and x[3*a]=="1" and subseq(u[::-1],x[3*a+1:])
    if not good: bad+=1; print("FAIL m=",m)
print("lower bound palindrome verified for m=1..80" if not bad else "FAILURES %d"%bad)
