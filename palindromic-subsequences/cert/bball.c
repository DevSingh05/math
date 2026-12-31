// bb.c — two-sided branch and bound over binary words of length N avoiding 000 and 111.
// Decides whether a word with LPS <= T exists (and counts them), using a table of valid lower bounds mm[k] <= m(k)
// (m(k) = min LPS over such words of length k) for k < N.
//
// Partial word: known prefix p (length a), unknown middle X (length g=N-a-b), known suffix of length b (rs[j]=w[N-1-j]).
// W[i][j] is a lower bound for LPS(w[i..N-j)) valid for every completion:
//   W[a][b] = mm[g];
//   W[i][j] = max( mm[N-i-j], W[i+1][j], W[i][j+1], W[i+1][j+1]+2 if p[i]==rs[j], PL[i] if j==b, SL[j] if i==a ),
// where PL[i]=LPS(p[i..a)) and SL[j]=LPS(rs[j..b)) are exact.  Every term is a valid lower bound because each factor of a
// word avoiding 000,111 avoids them too.  At a leaf (g=0) the recurrence is the usual interval recurrence, so W[0][0]=LPS(w).
// The first letter is fixed to 1 (complement symmetry), so counts are "up to complement".
//
// usage: bb N T mfile MODE [D R r]
//   MODE 0: count all words with LPS<=T; MODE 1: stop at the first one.
//   D R r : only explore the depth-D nodes whose running index is congruent to r mod R (for parallel runs).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MX 130
static int N,T,MODE,SD=-1,SR=1,Sr=0; static long long didx=0; static int stop=0;
static int mm[MX+2]; static unsigned char p[MX],rs[MX];
static unsigned char PL[MX+1][MX+2], SL[MX+1][MX+2];
static unsigned char W[MX+2][MX+2];
static long long cnt,nodes; static int nprint; static int PRMAX=5;
static int bound(int a,int b){ int g=N-a-b; const unsigned char*pl=PL[a],*sl=SL[b];
    for(int i=a;i>=0;i--){ for(int j=b;j>=0;j--){ int v;
            if(i==a&&j==b){ v=mm[g]; }
            else { v=mm[N-i-j]; if(i<a&&W[i+1][j]>v)v=W[i+1][j]; if(j<b&&W[i][j+1]>v)v=W[i][j+1]; if(i<a&&j<b&&p[i]==rs[j]&&W[i+1][j+1]+2>v)v=W[i+1][j+1]+2;
                   if(j==b&&pl[i]>v)v=pl[i]; if(i==a&&sl[j]>v)v=sl[j]; }
            W[i][j]=v; } }
    return W[0][0]; }
static int exact_lps(const unsigned char*w,int n){ static unsigned char L[MX+1][MX+1];
    for(int i=n-1;i>=0;i--){ L[i][i]=1; for(int j=i+1;j<n;j++){ if(w[i]==w[j]) L[i][j]=(j>i+1?L[i+1][j-1]:0)+2; else L[i][j]= L[i+1][j]>L[i][j-1]?L[i+1][j]:L[i][j-1]; } }
    return n?L[0][n-1]:0; }
static void rec(int a,int b){
    if(stop)return;
    if(a+b==SD){ long long k=didx++; if(k%SR!=Sr) return; }
    nodes++;
    if(a+b==N){ unsigned char w[MX]; for(int i=0;i<a;i++)w[i]=p[i]; for(int j=0;j<b;j++)w[N-1-j]=rs[j];
        for(int i=0;i+2<N;i++) if(w[i]==w[i+1]&&w[i+1]==w[i+2]) return;
        int v=exact_lps(w,N); if(v>T){ fprintf(stderr,"INTERNAL ERROR: leaf with LPS %d > T\n",v); exit(2);} // independent re-check
        cnt++; if(nprint<PRMAX){nprint++; printf("word "); for(int i=0;i<N;i++)putchar('0'+w[i]); printf(" LPS=%d\n",v);} if(MODE==1)stop=1; return; }
    if(a<=b){ for(int c=0;c<2;c++){
            if(a==0&&c==0)continue; if(a>=2&&p[a-1]==c&&p[a-2]==c)continue;
            p[a]=c; unsigned char*M=PL[a+1],*P=PL[a]; M[a+1]=0; M[a]=1;
            for(int i=a-1;i>=0;i--){ if(p[i]==c) M[i]=P[i+1]+2; else M[i]= M[i+1]>P[i]?M[i+1]:P[i]; }
            if(M[0]>T)continue; if(bound(a+1,b)<=T) rec(a+1,b); }
    } else { for(int c=0;c<2;c++){
            if(b>=2&&rs[b-1]==c&&rs[b-2]==c)continue;
            rs[b]=c; unsigned char*M=SL[b+1],*P=SL[b]; M[b+1]=0; M[b]=1;
            for(int i=b-1;i>=0;i--){ if(rs[i]==c) M[i]=P[i+1]+2; else M[i]= M[i+1]>P[i]?M[i+1]:P[i]; }
            if(M[0]>T)continue; if(bound(a,b+1)<=T) rec(a,b+1); }
    }
}
int main(int argc,char**argv){ if(argc<5){fprintf(stderr,"usage: bb N T mfile MODE [D R r]\n");return 1;}
    N=atoi(argv[1]); T=atoi(argv[2]); MODE=atoi(argv[4]); if(MODE==2){MODE=0;PRMAX=100000000;} if(argc>7){SD=atoi(argv[5]);SR=atoi(argv[6]);Sr=atoi(argv[7]);}
    for(int i=0;i<=MX;i++)mm[i]=-1; mm[0]=0;
    FILE*f=fopen(argv[3],"r"); int n,m; if(!f){perror("mfile");return 1;} while(fscanf(f,"%d %d",&n,&m)==2) if(n<=MX) mm[n]=m; fclose(f);
    for(int k=1;k<N;k++) if(mm[k]<0){fprintf(stderr,"missing m(%d)\n",k);return 1;}
    // for k>=N we may use T'=T+1 only if a previous run refuted T... keep it simple and safe: use the trivial bound for the whole word
    mm[N]=0;
    PL[0][0]=0; SL[0][0]=0; rec(0,0);
    printf("N=%d T=%d count=%lld nodes=%lld mode=%d split=%d/%d/%d\n",N,T,cnt,nodes,MODE,SD,SR,Sr); return 0; }
