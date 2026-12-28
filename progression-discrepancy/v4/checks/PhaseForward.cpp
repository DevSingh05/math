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
constexpr int K=18,A=12;
constexpr I L=10000;
vector<I> knots(){
    vector<I> r;
    for(I i=0;i<=140;++i)r.push_back(i*L/140);
    for(auto [a,b]:vector<pair<int,int>>{{270,285},{377,396},{409,425},{556,566},{576,590},{605,644},{702,728},{778,788}})
        for(int j=10*a;j<=10*b;j+=8)r.push_back(j);
    for(int x:{3816,3874,4133,4190,5806,5857,6128,6200,6325,7076,7210,7237})
        for(int j=x-12;j<=x+12;j+=3)r.push_back(j);
    sort(r.begin(),r.end());
    r.erase(unique(r.begin(),r.end()),r.end());
    return r;
}
const auto cuts=knots();
const int J=cuts.size()-1;
constexpr I D=1000000,scale=1000,G=1000000,Q=262144;
constexpr I potential=6*D;
constexpr array<I,12> wt={567,1331,758,1054,958,1331,569,1331,958,1054,758,1331};
void check(bool b){if(!b)throw runtime_error("unresolved inequality");}
I up(I p,I q){check(p>=0 && q>0);return (p+q-1)/q;}
struct Rat {I n,d;};
bool operator<(Rat a,Rat b){return a.n*b.d<b.n*a.d;}
I logcap(int a, I h){
    constexpr I S=1000000000;
    I u=up(S*((a-1)*D+h),(a+1)*D+h);
    check(0<=u && u<=847000000);
    I tot=1,v=u;
    for(I j=1;j<=127;j+=2) {
        tot+=up(2*v,j);
        v=I((Wide(v)*u*u+S*S-1)/(S*S));
    }
    return up(tot,S/D);
}
constexpr I P=1000000000;

constexpr I coeff[][3]={
 {1,1,579},{1,9,62},{2,3,1467},{2,8,112},
 {2,11,1038},{3,3,96},{3,14,148},{4,4,90},
 {4,8,425},{4,11,147},{4,13,588},{5,5,962},
 {5,10,747},{7,7,575},{8,8,18},{8,9,407}
};
constexpr I c1[][3]={
{1,2,9381},{1,7,3272},{1,16,4353},{1,17,2314},
{2,2,5202},{2,4,9446},{3,3,13098},{3,9,4242},
{4,9,2475},{4,10,1453},{5,5,5420},{5,10,9441},
{6,6,3716},{6,9,4555},{6,11,14623},{8,8,6652},
{9,9,22},};
constexpr I c3[][3]={
{1,7,1188},{4,5,269},{5,10,805},{6,6,673},
{6,11,328},{6,12,1480},};
int tab[5][19][Q],cs[Q];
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
    auto check_sum=[](auto& row,I expected){
        I total=0;
        for(auto [i,j,c]:row){
            check(1<=i && i<=j && i+j<=18 && c>0);
            total+=c;
        }
        check(total==expected);
    };
    check_sum(coeff,7461);
    check_sum(c1,99665);
    check_sum(c3,4743);
    for(I j=0;j<Q;j++){
        auto F=[&](I a,I b)->I{
            return I(cs[a*j%Q])+cs[b*j%Q]-P-cs[(a+b)*j%Q];
        };
        auto sum=[&](auto& row)->I{
            I y=0;
            for(auto [a,b,c]:row)y+=c*F(a,b);
            return y;
        };
        I h0=sum(coeff),h1=sum(c1),h3=sum(c3);
        check(100*P*1331+h1>=1400*P);
        check(8900*P+h3>=50*P);
        check(10000*P+h0>=60*P);
        auto set=[&](int k,Wide v){
            check(v>0);
            int n=int(v/(P*10000)-4);
            check(n>=5000 && n<=1900000);
            tab[k][0][j]=n;
        };
        // Weighted sums scaled by 10^10 P. Only the limiting multiplier
        // replaces F_{9,9} on the second lag by F_{36,36}.
        set(1,(Wide(133100)*P+h1+136*F(36,36))*100000);
        set(2,Wide(758)*(I(10000000)*P+21*h0)+I(256700000)*F(9,9));
        set(3,(Wide(105400)*P+h3)*100000);
        set(4,Wide(569)*(I(10000000)*P+17*h0));
    }
    for(int k=1;k<=4;k++){
        for(int i=1;i<=18;i++)for(I j=0;j<Q;j++)
            tab[k][i][j]=min(tab[k][i-1][j],tab[k][i-1][(j+(1<<(i-1)))%Q]);
        cout<<"minimum "<<k<<" "<<tab[k][18][0]<<endl;
    }
}
I power(I L,I U,int row){
    check(0<L && L<=U);
    I l=D*Q/(24*U), h=up(D*Q,24*L);
    I n=min(Q,1+h-l);
    int k=63-__builtin_clzll(n);
    return min(tab[row][k][l%Q],tab[row][k][(l+n-(1LL<<k))%Q]);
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
        auto l=max(Rat{cuts[i],L},Rat{L-a*cuts[j+1],cuts[j+1]}),h=Rat{cuts[i+1],L};
        if(j>0)h=min(h,Rat{L-a*cuts[j],cuts[j]});
        if(!(h<l))v.emplace_back(a,i,j,l,h);
    }
    return v;
}
int idx[12][12];
vector<array<int,2>> states;
vector<int> costs;
int node(int s,int i,int j){return (s*J+i)*J+j;}
constexpr I goal=27393;
struct Cell {Wide base=0,g=0,h=0;};
void add(int a,const Segment& u,const Segment& w){
    // Cache costs by the two residues and whether the q-weight is corrected.
    Cell bucket[5][12][13]={};
    for(int b=0;b<=(a<=3?K:5);b++)for(int m=1;m<(b?a*b:K+1);m++){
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
        for(int k=0;k<5;k++){
            I multiplier=k?power(L,U,k):G;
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
            auto& row=bucket[t%6==1||t%6==5?1:t==2||t==10?2:t%6==3?3:t==6?4:0][m][b];
            I weight=(t%4==0?wt[t]:1000);
            base+=weight*row.base;
            if(b==12) {du+=weight*row.g;dw+=weight*row.h;}
            else {ga+=weight*row.g;gb+=weight*row.h;}
        }
        Wide down=ga*u.w/(D*D)+Wide(goal)*D*G*u.discount/4;
        Wide left=gb*w.w/(D*D)+Wide(goal)*D*G*w.discount/4;
        Wide B=base+min(du,down)+min(dw,left);
        Wide z=B/(2*scale*D*G)-up(goal*(u.charge+w.charge),8*scale);
        check(-2000000000<=z && z<=2000000000);
        costs.push_back(int(z));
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
    // Store just the costs in construction order and reconstruct endpoints.
    vector<array<int,2>> positions[A];
    costs.reserve(330*J*J);
    for(int a=1;a<A;a++){
        auto parts=listparts(a);
        for(auto& part:parts)positions[a].push_back({part.i,part.j});
        for(auto& u:parts)for(auto& w:parts)add(a,u,w);
        cout<<a<<" bins "<<parts.size()<<" accumulated edges "<<costs.size()<<endl;
    }
    vector<I> H(states.size()*J*J);
    auto pass=[&](bool verify){
        size_t edge=0,changed=0;
        for(int a=1;a<A;++a){
            for(auto [i,j]:positions[a])for(auto [k,l]:positions[a]){
                for(auto [p,q]:states){
                    int from=node(idx[p][q],i,l),to=node(idx[q][(p+a*q)%12],j,k);
                    I bound=H[from]+costs[edge++];
                    if(H[to]>bound){
                        check(!verify && bound>=-potential);
                        H[to]=bound;
                        ++changed;
                    }
                }
            }
        }
        check(edge==costs.size());
        return changed;
    };
    for(int k=1;k<=60;k++){
        auto changed=pass(false);
        cout<<"pass "<<k<<" updates "<<changed<<" low "<<*min_element(H.begin(),H.end())<<endl;
        if(!changed)break;
    }
    pass(true);
    for(auto h:H)check(-potential<=h && h<=0);
    cout<<"verified "<<goal<<"/"<<4*scale<<" vertices "<<H.size()<<" edges "<<costs.size()<<"\n";
}
