#include <array>
#include <cstdio>
#include <cstring>
#include <algorithm>
#include <cstdlib>
#include <vector>
using namespace std;
using u=unsigned long long;
using ll=long long;
constexpr int N=9;
template<class T> using V=array<T,3>;
using U=V<u>;using I=V<int>;using M=V<I>;
template<class T> inline T dot(const V<T>&a,const V<T>&b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
template<class T> inline V<T> cross(const V<T>&a,const V<T>&b){return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
inline u inv(u x){u v=1;for(int i=0;i<6;i++)v*=2-x*v;return v;}
u binom(u x,int n){u f=1,a=1;for(int j=0;j<n;j++){f*=j+1;a*=x-j;}int b=__builtin_ctzll(f);return (a>>b)*inv(f>>b);}
int T,D,d,a,b,vs;
M m;
I k;
U z,h,K;
u gamma1, detinv, lambdainv;
U Q[N+1],rzero;
u S[N+1][N+1];
struct Word{
  char str[10];
  I alt;
  u C[N+1],E[N+1];
};
vector<Word> all[3];
void setup(){
  U nu{};
  for(int i=0;i<3;i++){K[i]=k[i];h[i]=(K[i]-z[i])>>1;}
  nu=cross(z,h);
  d=0;while(d<3&&!(nu[d]&1))d++;
  if(d==3){fprintf(stderr,"Minor not primitive\n");abort();}
  detinv=inv(nu[d]); a=(d+1)%3;b=(d+2)%3;
  for(int i=0;i<3;i++)rzero[i]=nu[i]*detinv;
  u lambda=T-2*gamma1;vs=__builtin_ctzll(lambda);lambdainv=inv(lambda>>vs);
  if(vs>4)abort();
  for(int n=0;n<=N;n++){
    for(int i=0;i<3;i++)Q[n][i]=binom(z[i],n+1);
    for(int j=0;j<=N;j++)S[n][j]=0;
  }
  S[0][0]=1;
  for(int i=1;i<=N;i++)for(int j=1;j<=i;j++)for(int l=1;l<=i;l++)
    S[i][j]+=S[i-l][j-1]*binom(2*gamma1,l);
}
void makewords(){
  for(int i=0;i<3;i++){
    all[i].clear();
    vector<int> p;
    for(int j=0;j<3;j++)for(int l=0;l<m[i][j];l++)p.push_back(j);
    do{
      Word w{};int sign=1;u v=0;int idx=0;
      for(int j:p){
        w.str[idx++]='0'+j;
        w.alt[j]+=sign;
        if(k[j]%2)sign=-sign;
        for(int n=0;n<=N;n++){
          u B=binom(v,n);
          w.C[n]+=B*K[j];
          if(j==d)w.E[n]+=B;
        }
        v+=z[j];
      }
      all[i].push_back(w);
    }while(next_permutation(p.begin(),p.end()));
  }
}
inline bool image(const I &x,const I &y,const I &z1){
  I c=cross(x,y);
  if(c!=I{}){if(k[2]==0&&k[0]==0&&k[1]==0)abort();}
  // Compute a column normal from the signed row entries.
  I a1={x[0],y[0],z1[0]},a2={x[1],y[1],z1[1]},a3={x[2],y[2],z1[2]};
  I normal=cross(a1,a2);
  if(normal==I{})normal=cross(a1,a3);
  if(normal==I{})normal=cross(a2,a3);
  if(normal==I{})return (a1!=I{}&&cross(a1,k)==I{})||(a2!=I{}&&cross(a2,k)==I{})||(a3!=I{}&&cross(a3,k)==I{});
  return !dot(k,normal);
}
inline int test(const Word&x,const Word&y,const Word&w){
  U R[N+1],G[N+1];u RK[N+1],Den[N+1];
  R[0]=G[0]=rzero;
  for(int n=1;n<=N;n++){
    u t=0,v=0;
    for(int i=0;i<n;i++){
      int j=n-i;
      t+=dot(G[i],U{x.C[j],y.C[j],w.C[j]});
      v-=dot(R[i],Q[j]);
      if(i)t-=RK[i]*Den[j];
    }
    if(t&((1ull<<vs)-1))return n;
    u q=(t>>vs)*lambdainv;
    RK[n]=q;
    if((q^v)&1)return n;
    u r=(q-v)>>1;
    R[n][a]=(v*h[b]-r*z[b])*detinv;
    R[n][b]=(r*z[a]-v*h[a])*detinv;
    R[n][d]=0;
    G[n]=U{};
    for(int i=1;i<=n;i++)for(int j=0;j<3;j++)G[n][j]+=S[n][i]*R[i][j];
    u den=0;
    for(int i=0;i<=n;i++)den+=dot(G[i],U{x.E[n-i],y.E[n-i],w.E[n-i]});
    Den[n]=den;
  }
  return 0;
}
#include <numeric>
inline I simple(I x){
 int g=gcd(x[0],gcd(x[1],x[2]));if(g)for(int &t:x) t/=g;
 for(int t:x)if(t!=0){if(t<0)for(int&v:x)v=-v;break;}
 return x;
}
I normal;
I acts(const I&z){return {dot(m[0],z),dot(m[1],z),dot(m[2],z)};}
bool parity(const I&z){
 if(T!=8)return true;
 I t=acts(z);
 for(int i=0;i<3;i++)if((z[i]-k[i])%2 || (t[i]-2*k[i])%4)return false;
 return true;
}
struct Term{
 int x,y,val;
};
ll nd=0,ne=0;
inline I grad(const Word&x){
 I g{};int t=0;
 for(int i=(int)strlen(x.str)-1;i>=0;i--){
  int c=x.str[i]-'0';g[c]+=t;t+=k[c];
 }
 return g;
}
inline bool nonzero(int n,const Term *F,const I&z){
 int ar[512],sgn[512],m=0;
 for(int i=0;i<n;i++){
  int v=F[i].x*z[0]+F[i].y*z[1];
  int j=0;
  while(j<m && ar[j]!=v)j++;
  if(j==m){ar[m]=v;sgn[m]=0;m++;}
  sgn[j]+=F[i].val;
 }
 for(int j=0;j<m;j++)if(sgn[j])return true;
 return false;
}
bool testline(const Word&x,const Word&y,const Word&w,const I&v){
 int p[3][3][8],sizes[3][3]={{}};
 const Word*t[3]={&x,&y,&w};
 for(int i=0;i<3;i++){
  int q=0;
  for(const char*s=t[i]->str;*s;s++){
   int j=*s-'0';
   p[i][j][sizes[i][j]++]=q;
   q+=v[j];
  }
 }
 int val[512],sgn[512],n=0;
 for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(a!=b){
  int c=3-a-b,sign=(a+1)%3==b?1:-1;
  for(int i=0;i<sizes[0][a];i++)for(int j=0;j<sizes[1][b];j++)for(int l=0;l<sizes[2][c];l++){
   int u=p[0][a][i]+p[1][b][j]+p[2][c][l],t=0;
   while(t<n&&val[t]!=u)t++;
   if(t==n){val[n]=u;sgn[n++]=0;}
   sgn[t]+=sign;
  }
 }
 for(int t=0;t<n;t++)if(sgn[t])return false;
 return true;
}
inline void emit(const Word&x,const Word&y,const Word&w,const I&v){
 if((T==6&&D==-16)||(T==10&&D==16)){
  I t=acts(v);if(cross(t,v)==I{})return;
 }
 printf("%s %s %s %d %d %d\n",x.str,y.str,w.str,v[0],v[1],v[2]);ne++;
}
void lines(const Word&x,const Word&y,const Word&w){
 I g=grad(x),h1=grad(y),h2=grad(w);
 for(int i=0;i<3;i++)g[i]=g[i]*normal[0]+h1[i]*normal[1]+h2[i]*normal[2];
 I v=simple(cross(normal,g));
 if(v!=I{}){
    if(parity(v)&&testline(x,y,w,v))emit(x,y,w,v);
    return;
 }
 nd++;
 const Word*t[3]={&x,&y,&w};
 I p[3][3][8];
 int sizes[3][3]={{}};
 for(int i=0;i<3;i++){
  I q{};
  for(const char*s=t[i]->str;*s;s++){
   int j=*s-'0';
   p[i][j][sizes[i][j]++]=cross(normal,q);
   q[j]++;
  }
 }
 I val[512];int sgn[512],n=0;
 for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(a!=b){
  int c=3-a-b,sign=(a+1)%3==b?1:-1;
  for(int i=0;i<sizes[0][a];i++)for(int j=0;j<sizes[1][b];j++)for(int l=0;l<sizes[2][c];l++){
   I u;
   for(int t=0;t<3;t++)u[t]=p[0][a][i][t]+p[1][b][j][t]+p[2][c][l][t];
   int t=0;while(t<n&&val[t]!=u)t++;
   if(t==n){val[n]=u;sgn[n++]=0;}
   sgn[t]+=sign;
  }
 }
 int first=0;while(first<n&&!sgn[first])first++;
 I seen[512];int ns=0;
 for(int t=first+1;t<n;t++)if(sgn[t]){
  I q;for(int i=0;i<3;i++)q[i]=val[t][i]-val[first][i];
  q=simple(q);if(!parity(q))continue;
  if(find(seen,seen+ns,q)!=seen+ns)continue;
  seen[ns++]=q;
  if(testline(x,y,w,q))emit(x,y,w,q);
 }
}

int main(int argc,char**argv){
  int t0=atoi(argv[1]),s0=atoi(argv[2]),limit=atoi(argv[3]);ll ord=0,drop[N+1]={};int nm=0;
  while(scanf("%d%d",&T,&D)==2){
    int bound=0;
    for(auto &row:m){int sum=0;for(int &i:row){scanf("%d",&i);sum+=i;}bound=max(bound,sum);}
    for(int &i:k)scanf("%d",&i);for(auto &i:z)scanf("%llu",&i);scanf("%llu",&gamma1);
    if(T!=t0||D!=s0||bound>limit)continue;
    normal={};
    for(int p=0;p<3&&normal==I{};p++){
      I c1,c2;for(int i=0;i<3;i++){c1[i]=m[i][p];c2[i]=m[i][(p+1)%3];}
      normal=simple(cross(c1,c2));
    }
    if(T!=8)setup();makewords();nm++;
    for(auto&x:all[0])for(auto&y:all[1])for(auto&w:all[2]){
      ord++;
      if(!image(x.alt,y.alt,w.alt))continue;
      int g=T==8?0:test(x,y,w);drop[g]++;
      if(!g)lines(x,y,w);
    }
  }
  fprintf(stderr,"T %d D %d B %d matrices %d ord %lld drops",t0,s0,limit,nm,ord);
  for(ll v:drop)fprintf(stderr," %lld",v);fprintf(stderr," null-deriv %lld pairs %lld\n",nd,ne);
}
