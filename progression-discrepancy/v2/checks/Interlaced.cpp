// Exact check for coupled corrections with weights modulo twelve.
// C++17 with signed 128-bit integers. Every bound is rounded outwards.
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
#define GRID 332
#endif
constexpr int J=GRID,K=18,A=12;
constexpr I D=1000000,scale=1000,G=1000000,Q=262144;
constexpr I potential=6*D;
constexpr array<I,12> wt={518,1367,762,1070,915,1367,520,1367,915,1070,762,1367};
void check(bool b){if(!b)throw runtime_error("unresolved inequality");}
I up(I p,I q){check(p>=0 && q>0);return (p+q-1)/q;}
struct Rat {I n,d;};
bool operator<(Rat a,Rat b){return a.n*b.d<b.n*a.d;}
I logcap(int a, I h){
    I u=up(D*((a-1)*D+h),(a+1)*D+h);
    check(0<=u && u<=847000);
    I tot=1,v=u;
    for(I j=1;j<=127;j+=2) {
        tot+=up(2*v,j);
        v=up(v*u*u,D*D);
    }
    return tot;
}
constexpr I P=1000000000;
constexpr I rp=24;
constexpr I coeff[][3]={
 {1,1,579},{1,9,62},{2,3,1467},{2,8,112},
 {2,11,1038},{3,3,96},{3,14,148},{4,4,90},
 {4,8,425},{4,11,147},{4,13,588},{5,5,962},
 {5,10,747},{7,7,575},{8,8,18},{8,9,407}
};
int tab[19][Q],cs[Q];
void gen_table(){
    // Row zero includes a guard for the cosine and linear interpolation errors.
    for(I j=0;j<Q;j++){
        I x=6283185307LL*min(j,Q-j)/Q;
        I y=Wide(x)*x/P;
        I c=P,z=P;
        for(I k=1;k<=14;k++){
            z=Wide(z)*y/(P*(2*k-1)*2*k);
            c+=k%2?-z:z;
        }
        check(abs(c)<=P+100);
        cs[j]=int(c);
    }
    I cnt=0;
    for(auto &v:coeff){
        cnt+=v[2];
        check(v[0]>0 && v[1]>0 && v[0]+v[1]<=17 && v[2]>0);
    }
    check(cnt==7461);
    I guard=4;
    for(I j=0;j<Q;j++){
        I tot=P*10000;
        for(auto &v:coeff){
            I a=v[0],b=v[1],c=v[2];
            tot+=c*(I(cs[a*j%Q])+cs[b*j%Q]-P-cs[(a+b)*j%Q]);
        }
        tab[0][j]=int(tot/(10*G)-guard);
        check(tab[0][j]>=G/200 && tab[0][j]<=3*G/2);
    }
    for(int i=1;i<=18;i++)for(I j=0;j<Q;j++)
        tab[i][j]=min(tab[i-1][j],tab[i-1][(j+(1<<(i-1)))%Q]);
    cout<<"minimum "<<tab[18][0]<<" guard "<<guard<<" sum "<<cnt<<endl;
}
I power(I L,I U,I r){
    check(0<L && L<=U);
    I l=D*Q/(r*U), h=up(D*Q,r*L);
    // Two overlapping blocks of the same size cover all enclosing samples.
    I n=min(Q,1+h-l);
    int k=63-__builtin_clzll(n);
    return min(tab[k][l%Q],tab[k][(l+n-(1LL<<k))%Q]);
}
struct Segment {
    int i,j;
    I lo,hi,w,charge,discount;
    I loRec[K+1][K*A]{},hiRec[K+1][K*A]{};
    Segment(int a,int x,int y,Rat l,Rat h):i(x),j(y){
        lo=l.n*D/l.d;hi=up(h.n*D,h.d);
        check(lo>=0 && hi<=D && hi>=lo);
        w=hi-lo;charge=logcap(a,hi);discount=D*w/(a*D+hi);
        for(int b=1;b<=K;b++)for(int m=1;m<a*b;m++) {
            loRec[b][m]=D*D/(m*D+b*hi);
            hiRec[b][m]=up(D*D,m*D+b*lo);
        }
    }
};
vector<Segment> listparts(int a){
    vector<Segment> v;
    for(int i=0;i<J;i++)for(int j=0;j<J;j++){
        auto l=max(Rat{i,J},Rat{J-a*(j+1),j+1}),h=Rat{i+1,J};
        if(j>0)h=min(h,Rat{J-a*j,j});
        if(!(h<l))v.emplace_back(a,i,j,l,h);
    }
    return v;
}
int idx[12][12];
vector<array<int,2>> states;
struct Edge {int from,to;I cost,scale0;};
vector<Edge> edges;
int node(int s,int i,int j){return (s*J+i)*J+j;}
constexpr I goal=6842;
struct Cell {Wide base=0,g=0,h=0;};
void add(int a,const Segment& u,const Segment& w){
    // Cache costs by the two residues and whether the q-weight is corrected.
    Cell bucket[4][12][13]={};
    for(int b=0;b<=K;b++)for(int m=1;m<(b?a*b:K+1);m++){
        I L,U; Wide du,dw;
        if(b==0) {
            L=(a*D+u.lo+w.lo)/(m*m);
            U=up(a*D+u.hi+w.hi,m*m);
            du=2*L*(u.w/(m*m));
            dw=2*L*(w.w/(m*m));
        } else {
            I l=u.loRec[b][m],r=w.loRec[b][a*b-m];
            L=(l+r)/b;
            U=up(u.hiRec[b][m]+w.hiRec[b][a*b-m],b);
            du=Wide(2*L)*l*l;
            dw=Wide(2*L)*r*r;
        }
        I f=power(L,U,24),g=power(L,U,6);
        for(int k=0;k<4;k++){
            I multiplier=k==1? (f*998+g*2)/1000 : k==2?(f*46+G*954)/1000:k==3?(f*55+G*945)/1000:G;
            auto& row=bucket[k][m%12][b?b%12:12];
            row.base+=Wide(multiplier)*L*L;
            row.g+=multiplier*du;
            row.h+=multiplier*dw;
        }
    }
    for(auto [p,q]:states){
        Wide base=0,du=0,dw=0,ga=0,gb=0;
        for(int m=0;m<12;m++)for(int b=0;b<=12;b++){
            int t=(m*q+b*p)%12;
            auto& row=bucket[t%6==1||t%6==5?1:t==2||t==10?2:t%6==3?3:0][m][b];
            base+=wt[t]*row.base;
            if(b==12) {du+=wt[t]*row.g;dw+=wt[t]*row.h;}
            else {ga+=wt[t]*row.g;gb+=wt[t]*row.h;}
        }
        Wide down=ga*u.w/(D*D)+Wide(goal)*D*G*u.discount;
        Wide left=gb*w.w/(D*D)+Wide(goal)*D*G*w.discount;
        Wide B=base+min(du,down)+min(dw,left);
        I z=I(B/(2*scale*D*G));
        edges.push_back({node(idx[p][q],u.i,w.j),node(idx[q][(p+a*q)%12],u.j,w.i),z,u.charge+w.charge});
    }
}
int main(){
    gen_table();
    for(int p=0;p<12;p++)for(int q=0;q<12;q++){
        if(gcd(gcd(p,q),12)!=1)continue;
        bool first=true;
        for(int t:{1,5,7,11})if(12*p+q > 12*(t*p%12)+(t*q%12))first=false;
        if(!first)continue;
        for(int t:{1,5,7,11})idx[t*p%12][t*q%12]=int(states.size());
        states.push_back({p,q});
    }
    check(states.size()==24);
    edges.reserve(330*J*J);
    for(int a=1;a<A;a++){
        auto parts=listparts(a);
        for(auto& u:parts)for(auto& w:parts)add(a,u,w);
        cout<<a<<" bins "<<parts.size()<<" accumulated edges "<<edges.size()<<endl;
    }
    auto test=[]()->bool{
    vector<I> H(states.size()*J*J);
    for(int k=0;k<30;k++){
        int n=0;
        for(auto e:edges)if(H[e.to]>H[e.from]+(e.cost-up(goal*e.scale0,2*scale))){
            H[e.to]=H[e.from]+(e.cost-up(goal*e.scale0,2*scale));
            ++n;
        }
        I low=*min_element(H.begin(),H.end());
        if(k%10==0 || !n) cout<<"pass "<<k+1<<" updates "<<n<<" low "<<low<<endl;
        if(low<-potential) return false;
        if(!n)break;
    }
    for(auto e:edges)if(e.cost-up(goal*e.scale0,2*scale)<H[e.to]-H[e.from])return false;
    for(auto h:H)check(-potential<=h && h<=0);
    cout<<"verified "<<goal<<"/"<<scale<<" vertices "<<H.size()<<" edges "<<edges.size()<<"\n";
    return true;
    };
    return test() ? 0 : 1;
}
