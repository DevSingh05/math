// bbw.c — second, independently written implementation of the exhaustive search (outside-in formulation).
// Partial word: prefix p (length a), suffix (length b, rs[j]=w[N-1-j]).  E[i][j] = LCS(p[0..i), rs[0..j)).
// For all i<=a, j<=b:  LPS(w) >= 2*E[i][j] + LPS(w[i..N-j)),  and  LPS(w[i..N-j)) >= mm[N-i-j],
//   >= LPS(p[i..a)) (when the factor contains p[i..a), i.e. always; we use it for j==b), >= LPS(rs[j..b)) (used for i==a).
// usage: bbw N T mfile [D R r]   -> counts words (first letter 1) with LPS <= T
#include <stdio.h>
#include <stdlib.h>
#define MX 130
static int N,T,SD=-1,SR=1,Sr=0; static long long didx,cnt,nodes;
static int mm[MX+2]; static unsigned char p[MX],rs[MX],E[MX+1][MX+1],PL[MX+1][MX+2],SL[MX+1][MX+2];
static int lps_exact(const unsigned char*w,int n){ static unsigned char A[MX+2],B[MX+2],C[MX+2]; unsigned char*a=A,*b=B,*c=C,*t;
    for(int i=0;i<=n;i++){a[i]=0;b[i]=1;} if(n<2)return n;
    for(int len=2;len<=n;len++){ for(int i=0;i+len<=n;i++){ int j=i+len-1; if(w[i]==w[j]) c[i]=a[i+1]+2; else c[i]=b[i]>b[i+1]?b[i]:b[i+1]; } t=a;a=b;b=c;c=t; }
    return b[0]; }
static void go(int a,int b){
    if(a+b==SD){ long long k=didx++; if(k%SR!=Sr) return; }
    nodes++;
    if(a+b==N){ unsigned char w[MX]; for(int i=0;i<a;i++)w[i]=p[i]; for(int j=0;j<b;j++)w[N-1-j]=rs[j];
        for(int i=0;i+2<N;i++) if(w[i]==w[i+1]&&w[i+1]==w[i+2]) return;
        if(lps_exact(w,N)<=T) cnt++; return; }
    if(a<=b){ // new prefix letter
        for(int c=(a==0);c<2;c++){ if(a>=2&&p[a-1]==c&&p[a-2]==c)continue; p[a]=c; int ok=1;
            PL[a+1][a+1]=0; PL[a+1][a]=1; for(int i=a-1;i>=0;i--) PL[a+1][i]= (p[i]==c)? PL[a][i+1]+2 : (PL[a+1][i+1]>PL[a][i]?PL[a+1][i+1]:PL[a][i]);
            E[a+1][0]=0; for(int j=1;j<=b;j++){ int v=E[a][j]; if(E[a+1][j-1]>v)v=E[a+1][j-1]; if(c==rs[j-1]&&E[a][j-1]+1>v)v=E[a][j-1]+1; E[a+1][j]=v; }
            for(int j=0;j<=b&&ok;j++){ int t=mm[N-(a+1)-j]; if(SL[b][j]>t)t=SL[b][j]; if(j==b&&PL[a+1][a+1]>t)t=PL[a+1][a+1]; if(2*E[a+1][j]+t>T)ok=0; }
            for(int i=0;i<=a&&ok;i++){ int t=mm[N-i-b]; if(PL[a+1][i]>t)t=PL[a+1][i]; if(2*E[i][b]+t>T)ok=0; }
            if(ok) go(a+1,b); }
    } else {
        for(int c=0;c<2;c++){ if(b>=2&&rs[b-1]==c&&rs[b-2]==c)continue; rs[b]=c; int ok=1;
            SL[b+1][b+1]=0; SL[b+1][b]=1; for(int j=b-1;j>=0;j--) SL[b+1][j]= (rs[j]==c)? SL[b][j+1]+2 : (SL[b+1][j+1]>SL[b][j]?SL[b+1][j+1]:SL[b][j]);
            E[0][b+1]=0; for(int i=1;i<=a;i++){ int v=E[i][b]; if(E[i-1][b+1]>v)v=E[i-1][b+1]; if(c==p[i-1]&&E[i-1][b]+1>v)v=E[i-1][b]+1; E[i][b+1]=v; }
            for(int i=0;i<=a&&ok;i++){ int t=mm[N-i-(b+1)]; if(PL[a][i]>t)t=PL[a][i]; if(2*E[i][b+1]+t>T)ok=0; }
            for(int j=0;j<=b&&ok;j++){ int t=mm[N-a-j]; if(SL[b+1][j]>t)t=SL[b+1][j]; if(2*E[a][j]+t>T)ok=0; }
            if(ok) go(a,b+1); }
    }
}
int main(int argc,char**argv){ N=atoi(argv[1]); T=atoi(argv[2]); if(argc>6){SD=atoi(argv[4]);SR=atoi(argv[5]);Sr=atoi(argv[6]);}
    FILE*f=fopen(argv[3],"r"); int n,m; for(int i=0;i<=MX;i++)mm[i]=-1; mm[0]=0; while(fscanf(f,"%d %d",&n,&m)==2) if(n<N) mm[n]=m; fclose(f);
    for(int k=1;k<N;k++) if(mm[k]<0){fprintf(stderr,"missing m(%d)\n",k);return 1;} mm[N]=0;
    for(int i=0;i<=MX;i++){E[i][0]=0;E[0][i]=0;} PL[0][0]=0; SL[0][0]=0; go(0,0);
    printf("bbw N=%d T=%d count=%lld nodes=%lld\n",N,T,cnt,nodes); return 0; }
