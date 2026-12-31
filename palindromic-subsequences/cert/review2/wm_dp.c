// Referee: plain dynamic programming for W_m = (110)^(4m+1)(100110)^m(100)^(4m+1).
// (1) LPS by the interval recurrence; (2) LCS(x, reverse x); (3) V_sigma for the six staircases (chains of matching cells
// restricted to the rectangles of the staircase); (4) the explicit palindrome u 1 u^R of the paper is a subsequence.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n; static char *x,*y; static int *zone;
static int lps(void){ int *a=calloc(n+2,sizeof(int)),*b=calloc(n+2,sizeof(int)),*c=calloc(n+2,sizeof(int)),*t;
    for(int i=0;i<=n;i++){a[i]=0;b[i]=1;}
    for(int len=2;len<=n;len++){ for(int i=0;i+len<=n;i++){int j=i+len-1; c[i]= x[i]==x[j]? a[i+1]+2 : (b[i]>b[i+1]?b[i]:b[i+1]);} t=a;a=b;b=c;c=t; }
    int r=b[0]; free(a);free(b);free(c); return r; }
// longest chain of matching cells inside allowed rectangles: D[i][j]= best chain starting at a cell >= (i,j)
static int chain(const int allowed[3][3]){ int *nx=calloc(n+2,sizeof(int)),*cu=calloc(n+2,sizeof(int)),*t;
    for(int i=n-1;i>=0;i--){ cu[n]=0; for(int j=n-1;j>=0;j--){ int v=nx[j]>cu[j+1]?nx[j]:cu[j+1];
            if(x[i]==y[j]&&allowed[zone[i]][zone[j]]&&nx[j+1]+1>v) v=nx[j+1]+1; cu[j]=v; } t=nx;nx=cu;cu=t; }
    int r=nx[0]; free(nx);free(cu); return r; }
static int issub(const char*u,int lu,const char*w,int lo,int hi){ int k=0; for(int i=lo;i<hi&&k<lu;i++) if(w[i]==u[k])k++; return k==lu; }
int main(int argc,char**argv){ int M=atoi(argv[1]); int bad=0;
    for(int m=1;m<=M;m++){ n=30*m+6; x=malloc(n+1); y=malloc(n+1); zone=malloc(n*sizeof(int)); int k=0;
        for(int t=0;t<4*m+1;t++){memcpy(x+k,"110",3);k+=3;} for(int t=0;t<m;t++){memcpy(x+k,"100110",6);k+=6;} for(int t=0;t<4*m+1;t++){memcpy(x+k,"100",3);k+=3;}
        if(k!=n){puts("length error");return 1;} x[n]=0; for(int i=0;i<n;i++){y[i]=x[n-1-i]; zone[i]= i<12*m+3?0:(i<18*m+3?1:2);} y[n]=0;
        if(strstr(x,"000")||strstr(x,"111")){puts("triple");return 1;}
        int L=lps(); int all[3][3]={{1,1,1},{1,1,1},{1,1,1}}; int C=chain(all);
        // six staircases: sequences of 2 R and 2 U steps
        int V[6],s=0; const char*paths[6]={"RUUR","RURU","RRUU","URRU","URUR","UURR"};
        for(int q=0;q<6;q++){ int al[3][3]={{0}}; int a=0,b=0; al[0][0]=1; for(int e=0;e<4;e++){ if(paths[q][e]=='R')a++; else b++; al[a][b]=1; } V[q]=chain(al); if(V[q]>s)s=V[q]; }
        // explicit palindrome
        int lu=11*m+1; char*u=malloc(2*lu+2); k=0; memcpy(u,"010",3);k=3; for(int t=0;t<2*m+1;t++){memcpy(u+k,"110",3);k+=3;} for(int t=0;t<m-1;t++){memcpy(u+k,"10110",5);k+=5;}
        if(k!=lu){puts("u length");return 1;} u[lu]='1'; for(int t=0;t<lu;t++)u[lu+1+t]=u[lu-1-t];
        int a3=3*(4*m+1); int okA=issub(u,lu,x,0,a3), okmid=(x[a3]=='1'), okR=issub(u+lu+1,lu,x,a3+1,n), okW=issub(u,2*lu+1,x,0,n);
        int ok=(L==22*m+3)&&(C==22*m+3)&&(s==C)&&okA&&okmid&&okR&&okW&&V[0]==21*m+2&&V[1]==22*m+3&&V[2]==22*m+3&&V[3]==V[0]&&V[4]==V[1]&&V[5]==V[2];
        if(!ok)bad++;
        printf("m=%2d n=%4d LPS=%4d 22m+3=%4d LCS(x,xR)=%4d V[s4,s5,s6,t4,t5,t6]=%d,%d,%d,%d,%d,%d palindrome(u in A,mid,uR after,whole)=%d%d%d%d %s\n",m,n,L,22*m+3,C,V[0],V[1],V[2],V[3],V[4],V[5],okA,okmid,okR,okW,ok?"OK":"MISMATCH");
        free(x);free(y);free(zone);free(u); }
    printf(bad?"%d MISMATCHES\n":"all m<=%d agree: LPS(W_m)=LCS=22m+3, V_s5=V_s6=22m+3, V_s4=21m+2, palindrome embeds\n",bad?bad:M); return 0; }
