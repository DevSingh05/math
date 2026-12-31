// Referee: recompute LPS of every word in "n L pred word" lines by LCS(w, reverse w) (quadratic DP, two rows).
// Checks length, alphabet, no 000/111, and prints per-length n, LPS so that the driver can compare.
#include <stdio.h>
#include <string.h>
#define MX 4096
static char w[MX+8]; static int P[MX+2],Q[MX+2];
int main(int argc,char**argv){ FILE*f=fopen(argv[1],"r"); int n,L,pred; if(!f)return 1;
    while(fscanf(f,"%d %d %d %4100s",&n,&L,&pred,w)==4){ int len=strlen(w),ok=(len==n);
        for(int i=0;i<len;i++) if(w[i]!='0'&&w[i]!='1')ok=0;
        if(strstr(w,"000")||strstr(w,"111"))ok=0;
        int *p=P,*q=Q,*t; for(int j=0;j<=len;j++)p[j]=0;
        for(int i=1;i<=len;i++){ q[0]=0; for(int j=1;j<=len;j++){ int v=p[j]>q[j-1]?p[j]:q[j-1]; if(w[i-1]==w[len-j]&&p[j-1]+1>v)v=p[j-1]+1; q[j]=v;} t=p;p=q;q=t; }
        printf("%d %d %d %d %d\n",n,p[len],L,pred,ok); }
    return 0; }
