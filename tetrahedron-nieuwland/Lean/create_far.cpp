#include <array>
#include <vector>
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
// Search for rational witnesses on the large-distortion tetrahedron region.
// Only the independent integer replay determines validity.
#include <cstdlib>
using namespace std;
struct V {
 double x,y,z;
 V operator+(V b)const{return {x+b.x,y+b.y,z+b.z};}
 V operator-(V b)const{return {x-b.x,y-b.y,z-b.z};}
 V operator*(double a)const{return {x*a,y*a,z*a};}
 double dot(V b)const{return x*b.x+y*b.y+z*b.z;}
 double sq()const{return dot(*this);}
 V cross(V b)const{return {y*b.z-z*b.y,z*b.x-x*b.z,x*b.y-y*b.x};}
 V unit()const{return *this*(1/sqrt(sq()));}
};
struct M {
 // symmetric upper-triangular
 double a,b,c,d,e,f;
 M operator+(M m)const{return {a+m.a,b+m.b,c+m.c,d+m.d,e+m.e,f+m.f};}
 M operator-(M m)const{return {a-m.a,b-m.b,c-m.c,d-m.d,e-m.e,f-m.f};}
 M operator*(double t)const{return {a*t,b*t,c*t,d*t,e*t,f*t};}
 V operator*(V v)const{return {a*v.x+b*v.y+c*v.z,b*v.x+d*v.y+e*v.z,c*v.x+e*v.y+f*v.z};}
 M adj()const{return {d*f-e*e,c*e-b*f,b*e-c*d,a*f-c*c,b*c-a*e,a*d-b*b};}
 double det()const{return a*(d*f-e*e)+b*(c*e-b*f)+c*(b*e-c*d);}
 double tr()const{return a+d+f;}
 double sq()const{return a*a+d*d+f*f+2*(b*b+c*c+e*e);}
 double q(V x)const{return x.dot(*this*x);}
 // test at least two positive eigenvalues
 bool pos2()const{return det()<0 && (tr()>0 || adj().tr()<0);}
 bool cert(V v)const{return adj().q(v)>1. && tr()*v.sq()>q(v)+1.;}
 V neg()const{
  // Eigenvector closest to most negative eigenvalue
  double t=tr()/3;
  M p=*this-M{t,0,0,t,0,t}; double s=sqrt(p.sq()/6);
  if(s<1e-14)return {1,0,0};
  double l=t-2*s*cos(acos(clamp(-p.det()/(2*s*s*s),-1.,1.))/3.);
  auto u=(*this-M{l,0,0,l,0,l}).adj();
  V x={u.a,u.b,u.c},y={u.b,u.d,u.e},z={u.c,u.e,u.f};
  if(x.sq()<y.sq())x=y;if(x.sq()<z.sq())x=z;
  return x.sq()>1e-25?x.unit():V{1,0,0};
 }
};
struct L{
 V x,y,z; // columns
 M D(M g,double q2)const{
   V a=g*x,b=g*y,c=g*z;
   return M{a.dot(x),a.dot(y),a.dot(z),b.dot(y),b.dot(z),c.dot(z)}-g*q2;
 }
};
using point=array<double,5>; // edge gaps from maximal squared AB
using simplex=array<point,6>;
using gramcell=array<M,6>;
constexpr V v[]={ {1,1,1},{1,-1,-1},{-1,1,-1},{-1,-1,1} };
vector<array<V,4>> images;
inline L basis(V A,V B,V C,V D){images.push_back({A,B,C,D});return {(A+B-C-D)*0.25,(A-B+C-D)*0.25,(A-B-C+D)*0.25};}
vector<L> maps;
void init(double a=0,double b=0){
 if(a==0){for(V A:v)for(V B:v)for(V C:v)for(V D:v){
   int distinct=1+(A-B).sq()/8+((C-A).sq()&&(C-B).sq())+((D-A).sq()&&(D-B).sq()&&(D-C).sq());
   if(distinct>=3)maps.push_back(basis(A,B,C,D));
 } return;}
 array<int,4> p={0,1,2,3};
 do{
   for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)for(int k=0;k<4;k++)if(i!=k&&j!=k){
    V q[4];q[p[0]]=v[i];q[p[1]]=v[j];q[p[2]]=v[k]*(1-a)+v[i]*a;q[p[3]]=v[k]*(1-b)+v[j]*b;
    maps.push_back(basis(q[0],q[1],q[2],q[3]));
   }
 }while(next_permutation(p.begin(),p.end()));
}
void extra(double a,double b,int type){
 array<int,4> p={0,1,2,3};
 do{
   for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(i!=j && (a!=b || i<j)) for(int k=0;k<4;k++)if(i!=k&&j!=k){
    int l=6-i-j-k;
    V q[4];q[p[0]]=v[i];q[p[1]]=v[j];q[p[2]]=v[k]*(1-a)+v[i]*a;q[p[3]]=v[l]*(1-b)+v[j]*b;
    if(type==3){q[p[2]]=v[k]*(1-a)+v[i]*a;q[p[3]]=v[j]*(1-b)+v[i]*b;} if(type==1){q[p[2]]=v[k]*(1-a)+v[i]*a;q[p[3]]=v[k]*(1-b)+v[i]*b;}
    if(type==2){q[p[1]]=v[i];q[p[2]]=v[j]*(1-a)+v[i]*a;q[p[3]]=v[j]*(1-b)+v[k]*b;}
    maps.push_back(basis(q[0],q[1],q[2],q[3]));
   }
 }while(next_permutation(p.begin(),p.end()));
}
inline M gram(point x){
 // squared lengths from reference scaled to 8
 double AB=1,AC=1-x[0],AD=1-x[1],BC=1-x[2],BD=1-x[3],CD=1-x[4];
 return {AC+BD+AD+BC-AB-CD,AD-BC,AC-BD,AB+CD+AD+BC-AC-BD,AB-CD,AB+CD+AC+BD-AD-BC};
}
constexpr double q2=1.03;
constexpr int maxDepth=40;
long long total=0;
long long bins[100][10]{},numFails=0;
vector<simplex> shapes;
V proposal(V x){
  return {round(x.x*100000),round(x.y*100000),round(x.z*100000)};
}
void emit(int code,V n){
 printf("%d %d %d %d\n",code,int(n.x),int(n.y),int(n.z));
}
int check(simplex& s,gramcell& g){
 M avg{};
 double u=0,v=0;
 for(auto x:s){u+=x[0]-x[2];v+=x[1]-x[3];}
 u=round(u*100000/6)/100000;v=round(v*100000/6)/100000;
 double h=0;
 for(auto x:s){
  h=max(h,.75-.5*(x[0]+x[2])-.5*(x[0]-x[2])*u+.25*u*u);
  h=max(h,.75-.5*(x[1]+x[3])-.5*(x[1]-x[3])*v+.25*v*v);
 }
 if(h<1./9.-1e-10){printf("2 %d %d\n",int(round(u*100000)),int(round(v*100000)));return 3;}
 for(int i=0;i<6;i++)avg=avg+(g[i]=gram(s[i]));
 avg=avg*(1./6);
 if(avg.det()<0||avg.adj().tr()<0){
  V n=proposal(avg.neg()); bool ok=true;
  for(M x:g)if(x.q(n)>-0.1){ok=false;break;}
  if(ok){emit(1,n);return 1;}
 }
 for(int i=0;i<maps.size();i++){
   auto &l=maps[i];M d=l.D(avg,q2);
   if(!d.pos2())continue;
   gramcell m;bool ok=true;
   for(int j=0;j<6;j++)if(!(m[j]=l.D(g[j],q2)).pos2()){ok=false;break;}
   if(!ok)continue;
   V n=proposal(d.neg());
   for(auto x:m)if(!x.cert(n)){ok=false;break;}
   if(ok){
     printf("3 %d %d %d",int(n.x),int(n.y),int(n.z));
     for(auto p:images.at(i))printf(" %d %d %d",int(round(100*p.x)),int(round(100*p.y)),int(round(100*p.z)));
     puts("");
     return 4+(i>=168)+(i>=456);
   }
 }
 return 0;
}
void rec(simplex &s,int dep){

 total++;
 gramcell g;
 int outcome=check(s,g);
 if(outcome){bins[dep][outcome]++;return;}
 if(dep==maxDepth){fprintf(stderr,"Unresolved cell. Discard this output.\n");exit(1);}
 double worst=0;int l=-1,r=-1;
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
  double d=(g[i]-g[j]).sq();
  if(d>worst){worst=d;l=i;r=j;}
 }
 auto a=s[l],b=s[r];point m;
 for(int i=0;i<5;i++)m[i]=(a[i]+b[i])/2;
 printf("0 %d %d\n",l,r);
 s[l]=m;rec(s,dep+1);s[l]=a;s[r]=m;rec(s,dep+1);s[r]=b;
}
int main(){
 init();
 init(.17,.17);
 {
  for(double x:{.25,.1,.5,.2,.8,.4,.3})init(x,x);
  for(double x:{.4,.3,.5,.6,.2,.25,.35})extra(x,x,0);
  extra(.07,.2,3);extra(.08,.16,2);extra(.08,.24,0);extra(.08,.24,1);extra(.1,.35,0);
 }
 array<int,5> order={0,1,2,3,4};
 do{
  if(order[0]==0||(order[0]==4&&order[1]==0)){
   simplex s{};for(int i=1;i<=5;i++){s[i]=s[i-1];s[i][order[i-1]]=1;}
   for(int i=1;i<=5;i++){
     simplex t;
     for(int j=1;j<=i;j++){t[j-1]=s[j];for(double &a:t[j-1])a*=.18;}
     for(int j=i;j<=5;j++)t[j]=s[j];
     shapes.push_back(t);
   }
  }
 }while(next_permutation(order.begin(),order.end()));
 fprintf(stderr,"maps %d shapes %d\n",(int)maps.size(),(int)shapes.size());
 for(auto s:shapes)rec(s,0);
 fprintf(stderr,"total nodes %lld\n",total);
}
