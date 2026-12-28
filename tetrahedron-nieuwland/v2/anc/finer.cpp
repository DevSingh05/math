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
int early=0,extralimit=0;double weight=0., boundary=.18,coeff=.02,threshold=1./3,base=1.014612; int runLimit=250000;
constexpr int maxDepth=75;
long long total=0,limitPlane=0;
int maxmap; long long rare=0;
void exhaustive(){
 array<int,4> p={0,1,2,3};
 do{
 if(p[0]>p[1])continue;
 for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(i!=j){
   for(int k=0;k<4;k++)for(int h=k+1;h<4;h++)for(int l=0;l<4;l++)for(int g=l+1;g<4;g++){
    V q[4];q[p[0]]=v[i];q[p[1]]=v[j];
    for(int a=0;a<20;a++)for(int b=0;b<20;b++){
     q[p[2]]=v[k]*(1-.05*a)+v[h]*(.05*a);
     q[p[3]]=v[l]*(1-.05*b)+v[g]*(.05*b);
     maps.push_back(basis(q[0],q[1],q[2],q[3]));
    }
   }
 }
 }while(next_permutation(p.begin(),p.end()));
}


void stalks() {
 array<int,4> p={0,1,2,3};
 do{
   for(int j=3;j<=118;j++){
    double b=j/200.;double H=(1-b+sqrt((1-b)*(1-b)+b*b*(b*b/4+1-b)))/(2*b*b)*2;
    // 4 b^2 H^2 -4(1-b)H - (2-b)^2=0.
    H=(1-b+sqrt((1-b)*(1-b)+b*b*(2-b)*(2-b)))/(2*b*b);
    double a=1-2*(H+1)*(2-b)/(4*H+1);
    for(int shift:{0,-1,1,-2,2,-4,4,-8,8}){
      double c=(round(a*200)+shift)/200.; if(c<0||c>1) continue;
      V A=v[p[0]],B=v[p[1]],C=v[p[2]],F=v[p[3]];
      V q[4];q[p[0]]=B*(1-c)+F*c;q[p[1]]=A*(1-b)+F*b;q[p[2]]=A;q[p[3]]=F;
      maps.push_back(basis(q[0],q[1],q[2],q[3]));
    }
   }
 }while(next_permutation(p.begin(),p.end()));
}
V proposal(V x);
int common(V &n,gramcell& m){
 for(int i=0;i<8;i++){
   V worst{};double quality=1;
   for(M x:m){
     if(x.cert(n))continue;
     auto a=x.adj(); V y=a*n;
     double gap=(n.dot(y)-2)/y.sq();
     if(gap<quality){worst=y*gap;quality=gap;}
   }
   if(quality==1)return 1;
   if(quality>=0) return 0;
   n=proposal((n-worst*.83).unit());
 }
 for(auto x:m)if(!x.cert(n))return 0;
 return 1;
}

long long bins[100][10]{},numFails=0;
vector<simplex> shapes;
V proposal(V x){
  return {round(x.x*100000),round(x.y*100000),round(x.z*100000)};
}
void emit(int code,V n){
 printf("%d %d %d %d\n",code,int(n.x),int(n.y),int(n.z));
}
int check(simplex& s,gramcell& g,int dep,bool dry=false){
 M avg{};
 double u=0,v=0;
 for(auto x:s){u+=x[0]-x[2];v+=x[1]-x[3];}
 u=round(u*100000/6)/100000;v=round(v*100000/6)/100000;
 double h=0;
 for(auto x:s){
  h=max(h,.75-.5*(x[0]+x[2])-.5*(x[0]-x[2])*u+.25*u*u);
  h=max(h,.75-.5*(x[1]+x[3])-.5*(x[1]-x[3])*v+.25*v*v);
 }
 if(h<threshold*threshold-1e-10){if(!dry)printf("2 %d %d\n",int(round(u*100000)),int(round(v*100000)));return 3;}
 for(int i=0;i<6;i++)avg=avg+(g[i]=gram(s[i]));
 avg=avg*(1./6);
 if(avg.det()<0||avg.adj().tr()<0){
  V n=proposal(avg.neg()); bool ok=true;
  for(M x:g)if(x.q(n)>-0.1){ok=false;break;}
  if(ok){if(!dry)emit(1,n);return 1;}
 }
 double r=0;for(auto x:s)for(double y:x)r=max(r,y);
 int lo=floor(10000*sqrt(max(1-r,0.))+1e-8);
 double goal=base+coeff*(10000-lo)/10000.;
 int expense=ceil(160000*goal*goal+1e-8);
 double q2=expense/160000.;
 for(int i=0;i<maps.size();i++){
   if(dry&&i==240)break; if(i==early&&dep<24)break;
   if(i==limitPlane && (dep<22||r<.42))break;
   if(i==maxmap&&dep<39)break;

   auto &l=maps[i];M d=l.D(avg,q2);
   if(!d.pos2())continue;
   gramcell m;bool ok=true;
   for(int j=0;j<6;j++)if(!(m[j]=l.D(g[j],q2)).pos2()){ok=false;break;}
   if(!ok)continue;
   V n=proposal(d.neg());
   ok=common(n,m);
   if(ok){
     if(dry)return 4;
     if(i>=early){
      if(++rare<20){fprintf(stderr,"found i=%d dep=%d count=%lld\n",i,dep,total);}
      swap(maps[early],maps[i]);swap(images[early],images[i]);i=early++;

     }
     printf("3 %d %d %d %d %d",lo,expense,int(n.x),int(n.y),int(n.z));
     for(auto p:images.at(i))printf(" %d %d %d",int(round(1000*p.x)),int(round(1000*p.y)),int(round(1000*p.z)));
     puts("");
     return 4+(i>=168)+(i>=456);
   }
 }
 return 0;
}
void rec(simplex &s,int dep){

 if(++total>runLimit){fprintf(stderr,"TOO MANY\n");exit(2);}
 gramcell g;
 int outcome=check(s,g,dep);
 if(outcome){bins[dep][outcome]++;return;}
 if(dep==maxDepth){fprintf(stderr,"failed total %lld\n",total);for(auto arr:s){for(auto x:arr)fprintf(stderr," %.8g",x);fprintf(stderr,"\n");}fprintf(stderr,"Unresolved cell. Discard this output.\n");exit(1);}
 double worst=0;int l=-1,r=-1;
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
  double d=(g[i]-g[j]).sq();
  if(d>worst){worst=d;l=i;r=j;}
 }
 if(weight>0) {
 double best=worst; int p=l,q=r;
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
  double d=(g[i]-g[j]).sq();if(d<weight*worst)continue;
  simplex a=s,b=s;gramcell t;
  for(int k=0;k<5;k++)a[i][k]=b[j][k]=(s[i][k]+s[j][k])/2;
  int count=bool(check(a,t,0,true))+bool(check(b,t,0,true));
  double sc=d+count*worst;
  if(sc>best){best=sc;p=i;q=j;}
 }
 l=p;r=q;
 }
 auto a=s[l],b=s[r];point m;
 for(int i=0;i<5;i++)m[i]=(a[i]+b[i])/2;
 printf("0 %d %d\n",l,r);
 s[l]=m;rec(s,dep+1);s[l]=a;s[r]=m;rec(s,dep+1);s[r]=b;
}
int main(int argc,char**argv){
 if(argc>5)boundary=atof(argv[5]);if(argc>1) coeff=atof(argv[1]); if(argc>2)threshold=atof(argv[2]); if(argc>3) runLimit=atoi(argv[3]);
 FILE *fp=fopen("palette.txt","r");if(!fp) return 2;
 double t; while(fscanf(fp,"%lf",&t)==1){ V q[4];q[0].x=t/100;
  for(int i=1;i<12;i++){if(fscanf(fp,"%lf",&t)!=1)return 2;(&q[i/3].x)[i%3]=t/100;}
  maps.push_back(basis(q[0],q[1],q[2],q[3]));}
 fclose(fp);early=maps.size();if(argc>6)weight=atof(argv[6]);
 init();
 init(.17,.17);
 {
  for(double x:{.25,.1,.5,.2,.8,.4,.3})init(x,x);
  for(double x:{.4,.3,.5,.6,.2,.25,.35})extra(x,x,0);
  extra(.07,.2,3);extra(.08,.16,2);extra(.08,.24,0);extra(.08,.24,1);extra(.1,.35,0);
 }
extra(.05,.25,3);extra(.05,.30,3);extra(.10,.30,3);
 extra(.05,.25,1);extra(.05,.30,1);extra(.1,.3,1);limitPlane=maps.size();stalks();
 for(int j=440;j<=620;j++){
   double b=j/2000.;
   double H=(1-b+sqrt((1-b)*(1-b)+b*b*(2-b)*(2-b)))/(2*b*b);
   double a=1-2*(H+1)*(2-b)/(4*H+1);
   for(int k:{0,-1,1,-3,3}){double c=(round(a*2000)+k)/2000.; if(c<=0)continue;
     array<int,4> p={0,1,2,3};
     do{
      V A=v[p[0]],B=v[p[1]],F=v[p[3]];
      V q[4];q[p[0]]=B*(1-c)+F*c;q[p[1]]=A*(1-b)+F*b;q[p[2]]=A;q[p[3]]=F;
      maps.push_back(basis(q[0],q[1],q[2],q[3]));
     }while(next_permutation(p.begin(),p.end()));
   }
 }
 maxmap=maps.size();exhaustive();array<int,5> order={0,1,2,3,4};
 do{
  if(order[0]==0||(order[0]==4&&order[1]==0)){
   simplex s{};for(int i=1;i<=5;i++){s[i]=s[i-1];s[i][order[i-1]]=1;}
   for(int i=1;i<=5;i++){
     simplex t;
     for(int j=1;j<=i;j++){t[j-1]=s[j];for(double &a:t[j-1])a*=boundary;}
     for(int j=i;j<=5;j++)t[j]=s[j];
     shapes.push_back(t);
   }
  }
 }while(next_permutation(order.begin(),order.end()));
 fprintf(stderr,"maps %d shapes %d\n",(int)maps.size(),(int)shapes.size());
 int id=0;
 for(auto s:shapes){
 if(argc<=4||atoi(argv[4])<0||atoi(argv[4])==id)rec(s,0);
 if(id%5==4)fprintf(stderr,"%d:%lld ",id,total);id++;
 }
 fprintf(stderr,"total nodes %lld\n",total);
}
