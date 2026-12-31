// bbk.c — min LPS over words of length N over a K-letter alphabet with no two consecutive equal letters (Conjecture 17 of
// Muellner–Ryzhikov: LPS >= (N-1)/(K-1)).  Two-sided branch and bound, outside-in bound as in bbw.c.
// Symmetry: letters are introduced in increasing order of first use during the search.
// usage: bbk K NMAX   -> computes m_K(n) for n=1..NMAX (bootstrapping its own table), prints one minimizer each
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MX 100
static int K,N,T; static long long cnt,nodes; static int FIRST=1,stop;
static int mm[MX+2]; static unsigned char p[MX],rs[MX],E[MX+1][MX+1],PL[MX+1][MX+2],SL[MX+1][MX+2]; static char ex[MX+1];
static int lps_exact(const unsigned char*w,int n){ static unsigned char A[MX+2],B[MX+2],C[MX+2]; unsigned char*a=A,*b=B,*c=C,*t;
    for(int i=0;i<=n;i++){a[i]=0;b[i]=1;} if(n<2)return n;
    for(int len=2;len<=n;len++){ for(int i=0;i+len<=n;i++){ int j=i+len-1; if(w[i]==w[j]) c[i]=a[i+1]+2; else c[i]=b[i]>b[i+1]?b[i]:b[i+1]; } t=a;a=b;b=c;c=t; }
    return b[0]; }
static void go(int a,int b,int used){
    if(stop)return; nodes++;
    if(a+b==N){ unsigned char w[MX]; for(int i=0;i<a;i++)w[i]=p[i]; for(int j=0;j<b;j++)w[N-1-j]=rs[j];
        for(int i=0;i+1<N;i++) if(w[i]==w[i+1]) return;
        if(lps_exact(w,N)<=T){ cnt++; if(!ex[0]){for(int i=0;i<N;i++)ex[i]='a'+w[i]; ex[N]=0;} if(FIRST)stop=1; } return; }
    int lim= used<K? used+1: K;
    if(a<=b){
        for(int c=0;c<lim;c++){ if(a>=1&&p[a-1]==c)continue; p[a]=c; int ok=1;
            PL[a+1][a+1]=0; PL[a+1][a]=1; for(int i=a-1;i>=0;i--) PL[a+1][i]= (p[i]==c)? PL[a][i+1]+2 : (PL[a+1][i+1]>PL[a][i]?PL[a+1][i+1]:PL[a][i]);
            E[a+1][0]=0; for(int j=1;j<=b;j++){ int v=E[a][j]; if(E[a+1][j-1]>v)v=E[a+1][j-1]; if(c==rs[j-1]&&E[a][j-1]+1>v)v=E[a][j-1]+1; E[a+1][j]=v; }
            for(int j=0;j<=b&&ok;j++){ int t=mm[N-(a+1)-j]; if(SL[b][j]>t)t=SL[b][j]; if(2*E[a+1][j]+t>T)ok=0; }
            for(int i=0;i<=a&&ok;i++){ int t=mm[N-i-b]; if(PL[a+1][i]>t)t=PL[a+1][i]; if(2*E[i][b]+t>T)ok=0; }
            if(ok) go(a+1,b, c==used?used+1:used); }
    } else {
        for(int c=0;c<lim;c++){ if(b>=1&&rs[b-1]==c)continue; rs[b]=c; int ok=1;
            SL[b+1][b+1]=0; SL[b+1][b]=1; for(int j=b-1;j>=0;j--) SL[b+1][j]= (rs[j]==c)? SL[b][j+1]+2 : (SL[b+1][j+1]>SL[b][j]?SL[b+1][j+1]:SL[b][j]);
            E[0][b+1]=0; for(int i=1;i<=a;i++){ int v=E[i][b]; if(E[i-1][b+1]>v)v=E[i-1][b+1]; if(c==p[i-1]&&E[i-1][b]+1>v)v=E[i-1][b]+1; E[i][b+1]=v; }
            for(int i=0;i<=a&&ok;i++){ int t=mm[N-i-(b+1)]; if(PL[a][i]>t)t=PL[a][i]; if(2*E[i][b+1]+t>T)ok=0; }
            for(int j=0;j<=b&&ok;j++){ int t=mm[N-a-j]; if(SL[b+1][j]>t)t=SL[b+1][j]; if(2*E[a][j]+t>T)ok=0; }
            if(ok) go(a,b+1, c==used?used+1:used); }
    }
}
int main(int argc,char**argv){ K=atoi(argv[1]); int NMAX=atoi(argv[2]); mm[0]=0;
    for(int i=0;i<=MX;i++){E[i][0]=0;E[0][i]=0;} PL[0][0]=0; SL[0][0]=0;
    for(N=1;N<=NMAX;N++){ int t0=N==1?1:mm[N-1];
        for(T=t0;;T++){ mm[N]=0; cnt=0;nodes=0;stop=0;ex[0]=0; go(0,0,0); if(cnt>0) break; fprintf(stderr,"  n=%d T=%d refuted, nodes=%lld\n",N,T,nodes); }
        mm[N]=T; int conj=(N-1+K-2)/(K-1); // ceil((N-1)/(K-1))
        printf("K=%d n=%d m=%d ceil((n-1)/(K-1))=%d %s ex=%s\n",K,N,T,conj, T<conj?"COUNTEREXAMPLE":"",ex); fflush(stdout); }
    return 0; }
