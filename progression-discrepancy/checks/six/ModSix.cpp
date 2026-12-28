// Integer certificate for the six residue classes. C++17.
#include <algorithm>
#include <array>
#include <vector>
#include <iostream>
#include <numeric>
#include <stdexcept>
using namespace std;
using I=long long;
using Wide=__int128_t;
#ifndef GRID
#define GRID 172
#endif
#ifndef COST
#define COST 6570
#endif
constexpr int J=GRID, K=14, A=12;
constexpr I D=1000000, scale=1000, goal=COST;
constexpr array<I,6> wt={424,1482,784,1044,784,1482};
constexpr I potential=6*D;
void check(bool b){if(!b)throw runtime_error("unresolved inequality");}
I up(I p,I q) { check(p>=0 && q>0);return (p+q-1)/q;}
struct Rat {I n,d;};
bool operator<(Rat a,Rat b){return a.n*b.d < a.d*b.n;}
I logcap(int a, Rat z){
    I u=up(D*((a-1)*z.d+z.n),(a+1)*z.d+z.n);
    check(0<=u && u<=847000);
    I tot=1,v=u;
    for(I j=1;j<=127;j+=2) {
        tot+=up(2*v,j);
        v=up(v*u*u,D*D);
    }
    return tot;
}
struct Segment {
    int i,j;
    I lo,hi,wide,charge,discount;
    I L[K+1][K*A]{},R[K+1][K*A]{};
    Segment(int a,int x,int y,Rat l,Rat h):i(x),j(y){
        lo=l.n*D/l.d;hi=up(h.n*D,h.d);
        check(lo>=0 && hi<=D && hi>=lo);
        wide=hi-lo;charge=logcap(a,{hi,D});
        discount=D*wide/(a*D+hi);
        for(int b=1;b<=K;b++)for(int m=1;m<a*b;m++) {
            L[b][m]=D*D/(m*D+b*hi);
            R[b][m]=D*D/((a*b-m)*D+b*hi);
        }
    }
};
vector<Segment> listparts(int a){
    vector<Segment> v;
    for(int i=0;i<J;i++)for(int j=0;j<J;j++) {
        auto l=max(Rat{i,J},Rat{J-a*(j+1),j+1}),h=Rat{i+1,J};
        if(j>0)h=min(h,Rat{J-a*j,j});
        if(!(h<l))v.emplace_back(a,i,j,l,h);
    }
    return v;
}
int idx[6][6],states;
struct Edge {int from,to;I cost;};
vector<Edge> E;
int node(int s,int i,int j){return (s*J+i)*J+j;}
void add(int a,int p,int q,const Segment& u,const Segment& w) {
    Wide base=0,du=0,dw=0;
    for(int m=1;m<=K;m++){
        I b=wt[(m*q)%6],x=(a*D+u.lo+w.lo)/(m*m);
        base+=Wide(b)*x*x;
        du+=2*b*x*(u.wide/(m*m));
        dw+=2*b*x*(w.wide/(m*m));
    }
    Wide ga=0,gb=0;
    for(int b=1;b<=K;b++)for(int m=1;m<a*b;m++){
        I W=wt[(m*q+b*p)%6],y=u.L[b][m],z=w.R[b][m];
        I x=(y+z)/b;
        base+=Wide(W)*x*x;
        ga+=Wide(2*W*x)*y*y;
        gb+=Wide(2*W*x)*z*z;
    }
    // Tangent at the upper endpoint for reciprocals and log.
    Wide down=ga*u.wide/(D*D)+Wide(goal)*D*u.discount;
    Wide left=gb*w.wide/(D*D)+Wide(goal)*D*w.discount;
    Wide B=base+min(du,down)+min(dw,left);
    I z=I(B/(2*scale*D))-up(goal*(u.charge+w.charge),2*scale);
    E.push_back({node(idx[p][q],u.i,w.j),node(idx[q][(p+a*q)%6],u.j,w.i),z});
}
int main(){
    for(int p=0;p<6;p++)for(int q=0;q<6;q++){
        if(gcd(gcd(p,q),6)!=1)continue;
        if(p*6+q > 6*((6-p)%6)+(6-q)%6)continue;
        idx[p][q]=idx[(6-p)%6][(6-q)%6]=states++;
    }
    check(states==12);
    for(int a=1;a<A;a++){
        auto parts=listparts(a);
        for(int p=0;p<6;p++)for(int q=0;q<6;q++){
            if(gcd(gcd(p,q),6)!=1 || p*6+q > 6*((6-p)%6)+(6-q)%6)continue;
            for(auto& u:parts)for(auto& w:parts)add(a,p,q,u,w);
        }
        cout<<a<<" bins "<<parts.size()<<" accumulated edges "<<E.size()<<endl;
    }
    vector<I> H(states*J*J);
    for(int k=0;k<150;k++){
        int n=0;
        for(auto e:E)if(H[e.to]>H[e.from]+e.cost){
            H[e.to]=H[e.from]+e.cost;
            ++n;
        }
        I low=*min_element(H.begin(),H.end());
        if(k%10==0 || !n) cout<<"pass "<<k+1<<" updates "<<n<<" low "<<low<<endl;
        if(low<-potential) return 1;
        if(!n)break;
    }
    for(auto e:E)if(e.cost<H[e.to]-H[e.from])return 2;
    for(auto h:H)check(-potential<=h && h<=0);
    cout<<"verified "<<goal<<"/"<<scale<<" vertices "<<H.size()<<" edges "<<E.size()<<"\n";
}
