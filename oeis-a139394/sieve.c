// Counts primes 6k-1 and 6k+1 in order of k; reports zeros/negatives of
// a(n) = A024899(n) - A024898(n), i.e. (k of n-th prime 6k+1) - (k of n-th prime 6k-1).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#define SEG (1<<18)
typedef uint64_t u64;
static unsigned char A[SEG], B[SEG]; // A: 6k-1 composite, B: 6k+1 composite
int main(int argc,char**argv){
  u64 KMAX = strtoull(argv[1],0,10);
  u64 lim = (u64)sqrtl((long double)(6*KMAX+1))+2;
  // small primes
  unsigned char *s = calloc(lim+1,1); u64 np=0; u64 *pr=malloc(sizeof(u64)*(lim/2+10));
  for(u64 i=2;i<=lim;i++){ if(!s[i]){ if(i>=5) pr[np++]=i; for(u64 j=i*i;j<=lim;j+=i) s[j]=1; } }
  u64 *na=malloc(sizeof(u64)*np), *nb=malloc(sizeof(u64)*np);
  // next k>=1 with 6k-1 = multiple of p, starting from p*p or larger multiple (not p itself)
  for(u64 i=0;i<np;i++){ u64 p=pr[i];
    // smallest multiple m>=p*p of p with m%6==5 -> k=(m+1)/6 ; m%6==1 -> k=(m-1)/6
    u64 m=p*p; while(m%6!=5) m+=p; na[i]=(m+1)/6;
    m=p*p; while(m%6!=1) m+=p; nb[i]=(m-1)/6;
  }
  u64 c5=0,c1=0; long long minD=1; u64 nzero=0,nneg=0; u64 next_report=1000000000ULL;
  for(u64 lo=1; lo<=KMAX; lo+=SEG){
    u64 hi=lo+SEG; // [lo,hi)
    memset(A,0,SEG); memset(B,0,SEG);
    for(u64 i=0;i<np;i++){ u64 p=pr[i]; if(p*p>6*hi+1) break;
      u64 k=na[i]; for(;k<hi;k+=p) A[k-lo]=1; na[i]=k;
      k=nb[i]; for(;k<hi;k+=p) B[k-lo]=1; nb[i]=k; }
    u64 top = hi<=KMAX+1?hi:KMAX+1;
    for(u64 k=lo;k<top;k++){
      int a5=!A[k-lo], a1=!B[k-lo];
      if(a5) c5++;
      if(a1){ c1++;
        if(c1>c5){ nneg++; if(nneg<=20) printf("NEG n=%llu k1=%llu prime=%llu c5=%llu\n",(unsigned long long)c1,(unsigned long long)k,(unsigned long long)(6*k+1),(unsigned long long)c5); }
        else if(c1==c5 && a5){ nzero++; if(nzero<=200) printf("ZERO n=%llu k=%llu twin=%llu,%llu\n",(unsigned long long)c1,(unsigned long long)k,(unsigned long long)(6*k-1),(unsigned long long)(6*k+1)); }
      }
      if(k==next_report){ printf("CHK k=%llu x=%llu c5=%llu c1=%llu pi=%llu nzero=%llu nneg=%llu\n",(unsigned long long)k,(unsigned long long)(6*k+1),(unsigned long long)c5,(unsigned long long)c1,(unsigned long long)(c5+c1+2),(unsigned long long)nzero,(unsigned long long)nneg); fflush(stdout); next_report+=1000000000ULL; }
    }
  }
  printf("END KMAX=%llu c5=%llu c1=%llu pi(6K+1)=%llu nzero=%llu nneg=%llu\n",(unsigned long long)KMAX,(unsigned long long)c5,(unsigned long long)c1,(unsigned long long)(c5+c1+2),(unsigned long long)nzero,(unsigned long long)nneg);
  return 0;
}
