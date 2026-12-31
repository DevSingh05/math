/* Referee check (a): LCS(W_m, reverse W_m) and LPS(W_m) by plain DP, m = 1..45. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static char x[2000], y[2000];
static int r0[2000], r1[2000];
static int build(int m){
    int a=4*m+1, n=0, k;
    for(k=0;k<a;k++){ memcpy(x+n,"110",3); n+=3; }
    for(k=0;k<m;k++){ memcpy(x+n,"100110",6); n+=6; }
    for(k=0;k<a;k++){ memcpy(x+n,"100",3); n+=3; }
    x[n]=0; return n;
}
static int lcs(const char*s,const char*t,int n){
    int *p=r0,*c=r1,*tmp,i,j;
    for(j=0;j<=n;j++) p[j]=0;
    for(i=1;i<=n;i++){
        c[0]=0;
        for(j=1;j<=n;j++){
            int v = p[j]>c[j-1]?p[j]:c[j-1];
            if(s[i-1]==t[j-1] && p[j-1]+1>v) v=p[j-1]+1;
            c[j]=v;
        }
        tmp=p;p=c;c=tmp;
    }
    return p[n];
}
/* interval recurrence: L[i][j] = LPS(x[i..j]) */
static int lps(const char*s,int n){
    static int L[1400][1400];
    int i,j;
    for(i=n-1;i>=0;i--){
        L[i][i]=1;
        for(j=i+1;j<n;j++){
            if(s[i]==s[j]) L[i][j]=(j==i+1?0:L[i+1][j-1])+2;
            else L[i][j]= L[i+1][j]>L[i][j-1]?L[i+1][j]:L[i][j-1];
        }
    }
    return L[0][n-1];
}
int main(void){
    int m,bad=0;
    for(m=1;m<=45;m++){
        int n=build(m),i,c,l,t=0;
        for(i=0;i<n;i++) y[i]=x[n-1-i];
        y[n]=0;
        for(i=0;i+2<n;i++) if(x[i]==x[i+1]&&x[i]==x[i+2]) t=1;
        for(i=0;i<n;i++) if(y[i]==x[i]) t|=2; /* reversal must equal complement */
        c=lcs(x,y,n); l=lps(x,n);
        printf("m=%2d n=%4d LCS(x,xR)=%4d LPS=%4d 22m+3=%4d %s%s\n",m,n,c,l,22*m+3,
               (c==22*m+3&&l==22*m+3&&n==30*m+6)?"ok":"MISMATCH", t?" STRUCTURE-FAIL":"");
        if(!(c==22*m+3&&l==22*m+3&&n==30*m+6)||t) bad++;
    }
    printf("bad=%d\n",bad);
    return bad!=0;
}
