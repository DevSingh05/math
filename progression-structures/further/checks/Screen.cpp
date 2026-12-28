#include <iostream>
#include <string>
#include <array>
#include <cstdio>
#include <cstring>
#include <algorithm>
#include <cstdlib>
#include <vector>
using namespace std;
using u=__uint128_t;
using ll=long long;
constexpr int N=22;
template<class T> using V=array<T,3>;
using U=V<u>;using I=V<int>;using M=V<I>;
template<class T> inline T dot(const V<T>&a,const V<T>&b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
template<class T> inline V<T> cross(const V<T>&a,const V<T>&b){return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
inline u inv(u x){u v=1;for(int i=0;i<8;i++)v*=2-x*v;return v;}
u binom(u x,int n){u f=1,a=1;for(int j=0;j<n;j++){f*=j+1;a*=x-j;}int b=__builtin_ctzll((unsigned long long)f);return (a>>b)*inv(f>>b);}
int T,degree;
int d,a,b,vs;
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
  u lambda=T-2*gamma1;vs=__builtin_ctzll((unsigned long long)lambda);lambdainv=inv(lambda>>vs);
  if(vs<2 || vs>4 || (1+vs)*degree>107)abort();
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

  // Compute a column normal from the signed row entries.
  I a1={x[0],y[0],z1[0]},a2={x[1],y[1],z1[1]},a3={x[2],y[2],z1[2]};
  I normal=cross(a1,a2);
  if(normal==I{})normal=cross(a1,a3);
  if(normal==I{})normal=cross(a2,a3);
  if(normal!=I{} && (dot(normal,a1)||dot(normal,a2)||dot(normal,a3))) abort();
  if(normal==I{})return (a1!=I{}&&cross(a1,k)==I{})||(a2!=I{}&&cross(a2,k)==I{})||(a3!=I{}&&cross(a3,k)==I{});
  return !dot(k,normal);
}
inline int test(const Word&x,const Word&y,const Word&w,int degree){
  U R[N+1],G[N+1];u RK[N+1],Den[N+1];
  R[0]=G[0]=rzero;
  for(int n=1;n<=degree;n++){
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


u readnum() {
 string s;
 if(!(cin>>s))abort();
 u r=0;
 for(char c:s) r=10*r+c-'0';
 return r;
}

int main(){
 int count;
 cin>>T>>degree>>count;
 if(degree<1||degree>N)abort();
 ll n=0,image_count=0,pass=0;
 for(int t=0;t<count;t++) {
   for(auto &row:m)for(int&i:row)cin>>i;
   for(int&i:k)cin>>i;
   for(u&i:z)i=readnum();
   gamma1=readnum();
   setup();
   makewords();
   for(auto&x:all[0])for(auto&y:all[1])for(auto&w:all[2]){
      n++;
      if(!image(x.alt,y.alt,w.alt)) continue;
      image_count++;
      if(!test(x,y,w,degree)) {
         pass++;
         cout<<x.str<<" "<<y.str<<" "<<w.str<<"\n";
      }
   }
 }
 cerr<<count<<" matrices, "<<n<<" orderings, "<<image_count<<" in image, "<<pass<<" passing degree "<<degree<<"\n";
}
