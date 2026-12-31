// Referee: plain enumeration (no pruning at all) of binary words of length N without 000/111, first letter 1.
// Prints min LPS, number of words attaining it, and the number with 4*LPS < 3(N-2).
// LPS is maintained by the interval recurrence along the DFS; every 4096th leaf is cross-checked against LCS(w, reverse w).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MX 64
static int N; static unsigned char w[MX]; static unsigned char L[MX+1][MX+2]; static long long hist[MX+1],leaves; static char ex[MX+1][MX+1];
static int lcsrev(void){ static int D[MX+1][MX+1]; for(int i=0;i<=N;i++)D[i][0]=D[0][i]=0;
    for(int i=1;i<=N;i++)for(int j=1;j<=N;j++){ int v=D[i-1][j]>D[i][j-1]?D[i-1][j]:D[i][j-1]; if(w[i-1]==w[N-j]&&D[i-1][j-1]+1>v)v=D[i-1][j-1]+1; D[i][j]=v;} return D[N][N]; }
static void rec(int k){ // L[k][i] = LPS(w[i..k))
    if(k==N){ int v=L[k][0]; if(!hist[v]){for(int i=0;i<N;i++)ex[v][i]='0'+w[i];} hist[v]++; if((leaves++&4095)==0 && lcsrev()!=v){puts("LPS/LCS MISMATCH");exit(3);} return; }
    for(int c=(k==0);c<2;c++){ if(k>=2&&w[k-1]==c&&w[k-2]==c)continue; w[k]=c;
        unsigned char*M=L[k+1],*P=L[k]; M[k+1]=0; M[k]=1;
        for(int i=k-1;i>=0;i--) M[i]= w[i]==c ? P[i+1]+2 : (M[i+1]>P[i]?M[i+1]:P[i]);
        rec(k+1); } }
int main(int argc,char**argv){ int a=atoi(argv[1]),b=atoi(argv[2]);
    for(N=a;N<=b;N++){ memset(hist,0,sizeof hist); leaves=0; L[0][0]=0; rec(0); int m=0; while(!hist[m])m++; long long viol=0; for(int v=0;v<=N;v++) if(4*v<3*(N-2)) viol+=hist[v];
        printf("n=%d m=%d minimisers(first letter 1)=%lld violators=%lld words=%lld ex=%s\n",N,m,hist[m],viol,leaves,ex[m]); fflush(stdout);} return 0; }
