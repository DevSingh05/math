// lpscheck.c — recomputes, by the plain interval recurrence, the LPS of every word in a file with lines "n L pred word"
// and checks: length n, no 000/111, LPS == L.  Independent of lpslib.py (which uses bit-parallel LCS with the reversal).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MX 4096
static short A[MX+2],B[MX+2],C[MX+2]; static char w[MX+8];
int main(int argc,char**argv){ FILE*f=fopen(argv[1],"r"); int n,L,pred,cnt=0,viol=0; if(!f)return 1;
    while(fscanf(f,"%d %d %d %4100s",&n,&L,&pred,w)==4){ if((int)strlen(w)!=n){printf("length mismatch at %d\n",n);return 1;}
        for(int i=0;i+2<n;i++) if(w[i]==w[i+1]&&w[i+1]==w[i+2]){printf("triple at %d\n",n);return 1;}
        short *a=A,*b=B,*c=C,*t; for(int i=0;i<=n;i++){a[i]=0;b[i]=1;}
        for(int len=2;len<=n;len++){ for(int i=0;i+len<=n;i++){ int j=i+len-1; if(w[i]==w[j]) c[i]=a[i+1]+2; else c[i]=b[i]>b[i+1]?b[i]:b[i+1]; } t=a;a=b;b=c;c=t; }
        int v=n==1?1:b[0]; if(v!=L){printf("LPS mismatch at n=%d: %d vs %d\n",n,v,L);return 1;}
        cnt++; if(4*v<3*(n-2))viol++; }
    printf("%d words rechecked by interval DP; %d of them have 4*LPS < 3(n-2)\n",cnt,viol); return 0; }
