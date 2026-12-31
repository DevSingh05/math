// min LPS over binary words of length N avoiding 000 and 111. DFS with incremental interval DP and pruning.
// usage: minlps N T  -> counts words of length N with LPS <= T (first letter fixed to 1 by complement symmetry), prints up to 20
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXN 80
static int N,T; static unsigned char w[MAXN]; static unsigned char L[MAXN+1][MAXN+2]; // L[n][i] = LPS(w[i..n-1]) column for prefix length n
static long long cnt=0; static int printed=0; static int best=1000;
static void rec(int n){
    if(n==N){ int v=L[n][0]; if(v<best)best=v; if(v<=T){cnt++; if(printed<20){printed++; for(int i=0;i<N;i++)putchar('0'+w[i]); printf(" %d\n",v);} } return; }
    for(int c=0;c<2;c++){
        if(n==0&&c==0)continue;
        if(n>=2&&w[n-1]==c&&w[n-2]==c)continue;
        w[n]=c;
        // new column for prefix length n+1: M[i]=LPS(w[i..n]); M[n]=1; M[n+1]=0
        unsigned char *M=L[n+1],*P=L[n];
        M[n+1]=0; M[n]=1;
        for(int i=n-1;i>=0;i--){
            if(w[i]==c) M[i]=P[i+1]+2; // LPS(w[i+1..n-1]) + 2
            else M[i]= M[i+1]>P[i]?M[i+1]:P[i];
        }
        if(M[0]<=T) rec(n+1);
    }
}
int main(int argc,char**argv){N=atoi(argv[1]);T=atoi(argv[2]); L[0][0]=0; rec(0); printf("N=%d T=%d count(first=1)=%lld best=%d\n",N,T,cnt,best); return 0;}
