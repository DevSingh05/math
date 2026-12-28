// Alternative graph test. Integer exponential enclosures and backward potentials.
#include <cstdint>
#include <vector>
#include <iostream>
#include <numeric>
#include <algorithm>
#include <stdexcept>
using i64=int64_t;
using big=__int128_t;
const i64 G=192, D=10000000, T=10000000000000LL;
const int cut=14;
void require(bool b){if(!b)throw std::runtime_error("incomplete verification");}
i64 ceilq(big a, big b){require(a>=0 && b>0);return (a+b-1)/b;}
// Finds t with exp(t/D) >= z/D using a lower polynomial. t need not be optimal.
i64 upper_log(i64 z){
    i64 l=0,r=3*D;
    auto passes=[&](i64 t){
        big term=T,s=term;
        for(int j=1;j<=32;++j){term=term*t/(j*D);s+=term;}
        return s*D>=big(z)*T;
    };
    require(passes(r));
    while(l+1<r){
        i64 m=(l+r)/2;
        if(passes(m))r=m;else l=m;
    }
    return r;
}
struct Interval { int cell, image; i64 low, high, loga;
    i64 span()const{return high-low;}
};
struct Link{int a,b; i64 c;};
int state[6][6], count;
int id(int s,int a,int b){return int((s*G+a)*G+b);}
std::vector<Link> links;
void build(int a){
    std::vector<Interval> bins;
    // Round the original grid outwards, then intersect with the
    // inverse image of a second rounded grid interval.
    for(int i=0;i<G;i++)for(int j=0;j<G;j++){
        i64 lo=i*D/G, hi=ceilq((i+1)*D,G);
        i64 v=j*D/G, V=ceilq((j+1)*D,G);
        lo=std::max(lo,D*D/V-a*D);
        if(v)hi=std::min(hi,ceilq(D*D,v)-a*D);
        if(lo<=hi)bins.push_back({i,j,lo,hi,upper_log(a*D+hi)});
    }
    for(auto x:bins)for(auto y:bins){
        big energy[36]={}, sx[36]={}, sy[36]={}, pos[36]={};
        for(i64 b=0;b<=cut;b++)for(i64 m=1;m<=(b?a*b-1:cut);m++){
            int e=int(m%6+6*(b%6));
            if(b==0){
                i64 r=(a*D+x.low+y.low)/(m*m);
                energy[e]+=big(r)*r;
                pos[e]+=2*big(D)*r/(m*m);
            }else{
                i64 M=m*D+b*x.high,N=(a*b-m)*D+b*y.high;
                big r=(big(a*D+x.high+y.high)*D*D)/(big(M)*N);
                energy[e]+=r*r;
                sx[e]+=2*r*D*D*D/(big(M)*M);
                sy[e]+=2*r*D*D*D/(big(N)*N);
            }
        }
        for(int p=0;p<6;p++)for(int q=0;q<6;q++){
            if(std::gcd(std::gcd(p,q),6)!=1) continue;
            big E=0,dx=0,dy=0,u=0;
            for(int z=0;z<36;z++){
                int l=(z%6)*q+(z/6)*p;
                int w=(l%2?(l%3?1482:1044):(l%3?784:424));
                E+=energy[z]*w; dx+=sx[z]*w;dy+=sy[z]*w;u+=pos[z]*w;
            }
            dx+=6570*big(D)*D*D/(a*D+x.high);
            dy+=6570*big(D)*D*D/(a*D+y.high);
            E+=std::min(u,dx)*x.span()/D+std::min(u,dy)*y.span()/D;
            i64 score=E/(2000*D)-ceilq(657*(x.loga+y.loga),200);
            links.push_back({id(state[p][q],x.cell,y.image),
                             id(state[q][(a*q+p)%6],x.image,y.cell),score});
        }
    }
    std::cout<<"digit "<<a<<" bins "<<bins.size()<<" links "<<links.size()<<std::endl;
}
int main(){
    for(int i=0;i<6;i++)for(int j=0;j<6;j++)
        if(std::gcd(std::gcd(i,j),6)==1)state[i][j]=count++;
    require(count==24);
    links.reserve(12500000);
    for(int i=11;i>=1;i--)build(i);
    std::vector<i64> f(count*G*G);
    for(int step=0;step<100;step++){
        auto g=f;
        for(auto e:links)g[e.a]=std::min(g[e.a],e.c+f[e.b]);
        if(g==f)break;
        f.swap(g);
    }
    for(auto e:links)require(f[e.a]<=e.c+f[e.b]);
    for(auto z:f)require(z>=-6*D && z<=0);
    std::cout<<"verified 657/100 on "<<f.size()<<" states; least potential "<<
        *std::min_element(f.begin(),f.end())<<"/"<<D<<"\n";
}
