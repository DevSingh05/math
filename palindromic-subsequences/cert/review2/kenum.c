// Referee: plain enumeration for Conjecture 17 of Muellner-Ryzhikov: words over K letters, no two consecutive equal letters,
// letters in order of first appearance (alphabet symmetry only); min LPS for each length.
#include <stdio.h>
#include <stdlib.h>
#define MX 40
static int K,N; static unsigned char w[MX],L[MX+1][MX+2]; static int best;
static void rec(int k,int used){ if(k==N){ if(L[k][0]<best)best=L[k][0]; return; }
    int lim=used<K?used+1:K;
    for(int c=0;c<lim;c++){ if(k&&w[k-1]==c)continue; w[k]=c; unsigned char*M=L[k+1],*P=L[k]; M[k+1]=0;M[k]=1;
        for(int i=k-1;i>=0;i--) M[i]= w[i]==c?P[i+1]+2:(M[i+1]>P[i]?M[i+1]:P[i]);
        rec(k+1,c==used?used+1:used);} }
int main(int argc,char**argv){ K=atoi(argv[1]); int nmax=atoi(argv[2]); for(N=1;N<=nmax;N++){ best=99; L[0][0]=0; rec(0,0); printf("%d %d\n",N,best); fflush(stdout);} return 0; }
