// Referee's own two-sided search.  Counts the words w of length N over {0,1} without 000/111, with LAST letter 1,
// that have LPS(w) <= T.  (By reversal this equals the number with first letter 1.)
// Word = prefix p[0..a) + unknown middle + suffix, the suffix stored reversed: r[j] = w[N-1-j], j < b.
// Sound pruning (Lemma 3.1 of the paper): for i<=a, j<=b
//     LPS(w) >= 2*LCS(p[0..i), r[0..j)) + max( mt[N-i-j], LPS(p[i..a)), LPS(r[j..b)) ),
// where mt[k] is a proven lower bound for m(k), k < N (mt[N] = 0; with USEM=0 all mt are 0, so no table is needed).
// Suffix letters are added first (b <= a  ->  extend suffix), the opposite of the authors' programs.
// CHECK=1 re-evaluates the full bound over all (i,j) at every node and aborts if it differs from the incremental one.
// usage: two N T USEM mfile CHECK [D R r]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MX 128
static int N,T,USEM,CHECK,SD=-1,SR=1,Sr=0; static long long sidx,cnt,nodes; static int mt[MX+2],best=999;
static unsigned char p[MX+1],r[MX+1]; static unsigned char E[MX+1][MX+1],PL[MX+1][MX+2],SL[MX+1][MX+2]; static char exw[MX+1];
static inline int mx(int a,int b){return a>b?a:b;}
static int lps_full(const unsigned char*w,int n){ static unsigned char D[MX+1][MX+1]; if(n==0)return 0;   // via LCS(w, reverse w)
    for(int i=0;i<=n;i++)D[i][0]=D[0][i]=0;
    for(int i=1;i<=n;i++)for(int j=1;j<=n;j++){ int v=mx(D[i-1][j],D[i][j-1]); if(w[i-1]==w[n-j])v=mx(v,D[i-1][j-1]+1); D[i][j]=v; } return D[n][n]; }
static int fullbound(int a,int b){ int B=0; for(int i=0;i<=a;i++)for(int j=0;j<=b;j++){ int t=mx(mt[N-i-j],mx(PL[a][i],SL[b][j])); B=mx(B,2*E[i][j]+t);} return B; }
static void go(int a,int b){
    if(a+b==SD){ long long k=sidx++; if(k%SR!=Sr) return; }
    nodes++;
    if(a+b==N){ unsigned char w[MX]; for(int i=0;i<a;i++)w[i]=p[i]; for(int j=0;j<b;j++)w[N-1-j]=r[j];
        for(int i=0;i+2<N;i++) if(w[i]==w[i+1]&&w[i+1]==w[i+2]) return;
        int v=lps_full(w,N); if(v<=T){ if(v<best){best=v; for(int i=0;i<N;i++)exw[i]='0'+w[i]; exw[N]=0;} cnt++; } return; }
    if(b<=a){ // extend the suffix (leftwards)
        for(int c=(b==0);c<2;c++){ if(b>=2&&r[b-1]==c&&r[b-2]==c)continue; r[b]=c; int nb=b+1;
            unsigned char*S=SL[nb],*Q=SL[b]; S[nb]=0; S[b]=1; for(int j=b-1;j>=0;j--) S[j]= r[j]==c ? Q[j+1]+2 : mx(S[j+1],Q[j]);
            E[0][nb]=0; for(int i=1;i<=a;i++){ int v=mx(E[i][b],E[i-1][nb]); if(p[i-1]==c)v=mx(v,E[i-1][b]+1); E[i][nb]=v; }
            int B=0;
            for(int i=0;i<=a;i++) B=mx(B, 2*E[i][nb]+mx(mt[N-i-nb],PL[a][i]));        // new column j = nb
            for(int j=0;j<=b;j++) B=mx(B, 2*E[a][j]+mx(mt[N-a-j],S[j]));              // updated suffix LPS, i = a
            if(CHECK){ int F=fullbound(a,nb); if((F>T)!=(B>T)){ // only the prune decision must agree at nodes whose parent passed
                    fprintf(stderr,"CHECK: incremental %d vs full %d at a=%d b=%d\n",B,F,a,nb); exit(4);} }
            if(B<=T) go(a,nb); }
    } else {   // extend the prefix (rightwards)
        for(int c=0;c<2;c++){ if(a>=2&&p[a-1]==c&&p[a-2]==c)continue; p[a]=c; int na=a+1;
            unsigned char*S=PL[na],*Q=PL[a]; S[na]=0; S[a]=1; for(int i=a-1;i>=0;i--) S[i]= p[i]==c ? Q[i+1]+2 : mx(S[i+1],Q[i]);
            E[na][0]=0; for(int j=1;j<=b;j++){ int v=mx(E[a][j],E[na][j-1]); if(r[j-1]==c)v=mx(v,E[a][j-1]+1); E[na][j]=v; }
            int B=0;
            for(int j=0;j<=b;j++) B=mx(B, 2*E[na][j]+mx(mt[N-na-j],SL[b][j]));        // new row i = na
            for(int i=0;i<=a;i++) B=mx(B, 2*E[i][b]+mx(mt[N-i-b],S[i]));              // updated prefix LPS, j = b
            if(CHECK){ int F=fullbound(na,b); if((F>T)!=(B>T)){ fprintf(stderr,"CHECK: incremental %d vs full %d at a=%d b=%d\n",B,F,na,b); exit(4);} }
            if(B<=T) go(na,b); }
    }
}
int main(int argc,char**argv){ if(argc<6){fprintf(stderr,"usage: two N T USEM mfile CHECK [D R r]\n");return 1;}
    N=atoi(argv[1]); T=atoi(argv[2]); USEM=atoi(argv[3]); CHECK=atoi(argv[5]); if(argc>8){SD=atoi(argv[6]);SR=atoi(argv[7]);Sr=atoi(argv[8]);}
    if(N>MX-2)return 1; for(int k=0;k<=MX+1;k++)mt[k]=0;
    if(USEM){ int seen[MX+2]={0}; FILE*f=fopen(argv[4],"r"); int n,m; if(!f){perror("mfile");return 1;} while(fscanf(f,"%d %d",&n,&m)==2) if(n>=1&&n<N){mt[n]=m;seen[n]=1;} fclose(f);
        for(int k=1;k<N;k++) if(!seen[k]){fprintf(stderr,"missing m(%d)\n",k);return 1;} }
    mt[N]=0; mt[0]=0;
    for(int i=0;i<=MX;i++){E[i][0]=0;E[0][i]=0;} PL[0][0]=0; SL[0][0]=0; go(0,0);
    printf("N=%d T=%d usem=%d count=%lld nodes=%lld best=%d ex=%s\n",N,T,USEM,cnt,nodes,cnt?best:-1,cnt?exw:"-"); return 0; }
