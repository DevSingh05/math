// Backward potential check for the two clocks. C++17 with signed 128-bit integers.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
#ifndef TARGET
#define TARGET 27393
#endif
using namespace std;
using Z = int64_t;
using Wide = __int128_t;
constexpr int Q=1<<17, N=24, K=18;
constexpr Z D=1<<19, M=1000000, P=1000000000000LL, target=TARGET;
void check(bool ok) { if(!ok) throw runtime_error("inequality failed"); }
Z up(Z n,Z d) { check(n>=0 && d>0); return (n+d-1)/d; }

// Weighted multipliers in the cosine basis, in units of 10^-10.
int block[4][18][Q];
void tabulate() {
    constexpr Z beta[4][73]={
    {
      3329900000,1932000000,2923100000,2105700000,817200000,2028100000,406600000,
      327200000,1003200000,1131600000,547400000,1462300000,-795800000,-247500000,
      -145300000,-1399600000,-229900000,-1666200000,-233600000,0,0,
      0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,
      0,27200000,0,0,0,0,0,
      0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,
      0,0,0,0,0,0,0,
      0,0,-13600000},
    {
      7204535802,19419960,32440884,28763826,21330120,19165272,-1528128,
      18305700,14167020,520865542,-6192102,18862830,-6765150,-7163100,
      -6796986,-14230692,-286524,-18194274,-256700000},
    {
      10065700000,118800000,0,0,26900000,107400000,315400000,
      118800000,-118800000,-26900000,80500000,32800000,80700000,0,
      0,-80500000,0,-32800000,-148000000},
    {
      5617829747,11801060,19713574,17479111,12961820,11646292,-928608,
      11123950,8608970,4536637,-3762797,11462505,-4111025,-4352850,
      -4130371,-8647662,-174114,-11056239}};
    array<Z,Q/2+1> cosine;
    for(int j=0;j<=Q/2;++j) {
        Z t=6283185307179LL*min(j,Q/2-j)/Q;
        Z y=Wide(t)*t/P, z=P;
        for(Z k=16;k>0;--k) {
            z=P-Wide(z)*y/(P*(2*k)*(2*k-1));
            check(0<=z && z<=P);
        }
        cosine[j]=(j>Q/4 ? -z : z);
    }
    for(int r=0;r<4;++r) {
        for(int j=0;j<Q;++j) {
            Wide total=0;
            for(int k=0;k<=72;++k) {
                int i=k*j%Q;
                total+=Wide(beta[r][k])*cosine[min(i,Q-i)];
            }
            check(total>0);
            block[r][0][j]=int(total/(10000*P)-2);
            check(block[r][0][j]>=M/200 && block[r][0][j]<=19*M/10);
        }
        for(int k=1;k<=17;++k) for(int j=0;j<Q;++j)
            block[r][k][j]=min(block[r][k-1][j],block[r][k-1][(j+(1<<(k-1)))%Q]);
        cout<<"minimum "<<r<<" "<<block[r][17][0]<<" guard 2"<<endl;
    }
}
Z envelope(Z lo,Z hi,int row) {
    Z a=D*Q/(24*hi), b=up(D*Q,24*lo);
    Z n=min<Z>(Q,b-a+1);
    int k=63-__builtin_clzll(n);
    return min(block[row][k][a%Q],block[row][k][(b+1-(1<<k))%Q]);
}

Z log_upper(Z arg) {
    auto passes=[&](Z x) {
        Z term=P, total=P;
        for(Z i=1;i<=24;++i) {
            term=Wide(term)*x/(D*i);
            total+=term;
        }
        return Wide(total)*D>=Wide(arg)*P;
    };
    Z l=-1, r=3*D;
    check(passes(r));
    while(r-l>1) {
        Z mid=(r+l)/2;
        if(passes(mid)) r=mid;
        else l=mid;
    }
    return r;
}
struct Step { int i,j; Z lo,hi,width,charge,discount; };
constexpr Z L=10000;
vector<Z> knots(){
    vector<Z> r;
    for(Z i=0;i<=140;++i)r.push_back(i*L/140);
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
vector<Step> grid(Z a) {
    vector<Step> list;
    for(int i=0;i<J;++i) for(int j=0;j<J;++j) {
        if((a*L+cuts[i])*cuts[j]>L*L || (a*L+cuts[i+1])*cuts[j+1]<L*L) continue;
        Z l=max(D*cuts[i]/L,D*L/cuts[j+1]-a*D);
        Z h=up(D*cuts[i+1],L);
        if(j) h=min(h,up(D*L,cuts[j])-a*D);
        check(0<=l && l<=h && h<=D);
        list.push_back({i,j,l,h,h-l,log_upper(a*D+h),D*(h-l)/(a*D+h)});
    }
    return list;
}

// Primitive (p,q) and unrestricted (b,m), both up to unit multiplication.
// The latter have the same weight and clock choices throughout an orbit.
constexpr int B=50;
int orbit[12][12], state[12][12], choice[B][N], next_state[12][N];
void residues() {
    int n=0, t=0;
    for(int p=0;p<12;++p) for(int q=0;q<12;++q) {
        if(orbit[p][q]) continue;
        ++t;
        bool primitive=gcd(gcd(p,q),12)==1;
        n+=primitive;
        for(int r:{1,5,7,11}) {
            orbit[p*r%12][q*r%12]=t;
            if(primitive) state[p*r%12][q*r%12]=n;
        }
    }
    check(t==B && n==N);
    for(int p=0;p<12;++p) for(int q=0;q<12;++q) if(state[p][q]) {
        int s=state[p][q]-1;
        for(int a=1;a<=11;++a) {
            int dest=state[q][(p+a*q)%12];
            check(dest && (!next_state[a][s] || next_state[a][s]==dest));
            next_state[a][s]=dest;
        }
        for(int b=0;b<12;++b) for(int m=0;m<12;++m) {
            int &c=choice[orbit[b][m]-1][s], d=gcd(p*b+q*m,12);
            check(!c || c==d);
            c=d;
        }
    }
}

// For each slope direction collect the base and the two full-width increments.
// Store the four weighted kernels separately until after summation.
struct Triple {
    Wide base=0, u=0, v=0;
    void add(Z w, Z x, Z y, Z z) {
        base+=Wide(w)*x; u+=Wide(w)*y; v+=Wide(w)*z;
    }
    void combine(Z w,const Triple& t) {
        base+=w*t.base; u+=w*t.u; v+=w*t.v;
    }
    void append(const Triple& t) {
        base+=t.base; u+=t.u; v+=t.v;
    }
};
struct Bucket {
    Triple plain, values[4];
    void mix(int k, Triple sums[N]) const {
        Triple w[13]{};
        w[1].combine(M,values[0]);
        w[2].combine(M,values[1]);
        w[3].combine(M,values[2]);
        w[4].combine(958*1000,plain);
        w[6].combine(M,values[3]);
        w[12].combine(567*1000,plain);
        for(int s=0;s<N;++s) sums[s].append(w[choice[k][s]]);
    }
};

vector<int32_t> costs;
void rectangle(Z a,const Step& u,const Step& v) {
    Bucket inc[B]{}, dec[B]{};
    for(Z b=0;b<=(a<=3?K:5);++b) for(Z m=1;m<=(b ? b*a-1 : K);++m) {
        Z lo,hi,du,dv;
        if(!b) {
            lo=(a*D+u.lo+v.lo)/(m*m);
            hi=up(a*D+u.hi+v.hi,m*m);
            du=dv=D*D/(m*m);
        } else {
            Z A=m*D+b*u.hi, C=(a*b-m)*D+b*v.hi;
            lo=D*D*(a*D+u.hi+v.hi)/(A*C);
            hi=up(D*D*(a*D+u.lo+v.lo),(m*D+b*u.lo)*((a*b-m)*D+b*v.lo));
            du=D*D/A; du*=du;
            dv=D*D/C; dv*=dv;
        }
        check(0<lo && lo<=hi && hi<=13*D);
        Z x=lo*lo;
        Z y=Wide(2*lo)*du*u.width/(D*D);
        Z z=Wide(2*lo)*dv*v.width/(D*D);
        Bucket& k=(b ? dec : inc)[orbit[b%12][m%12]-1];
        k.plain.add(M,x,y,z);
        for(int r=0;r<4;r++) k.values[r].add(envelope(lo,hi,r),x,y,z);
    }
    Triple rising[N]{}, falling[N]{};
    for(int k=0;k<B;++k) {
        if(inc[k].plain.base) inc[k].mix(k,rising);
        if(dec[k].plain.base) dec[k].mix(k,falling);
    }
    constexpr Z denom=2*1000*1000*M*D, logscale=target*250*M*D;
    for(int s=0;s<N;++s) {
        const auto& r=rising[s]; const auto& f=falling[s];
        Wide c=r.base+f.base-Wide(logscale)*(u.charge+v.charge)
             +min(r.u,f.u+Wide(logscale)*u.discount)
             +min(r.v,f.v+Wide(logscale)*v.discount);
        Wide fixed=c>=0 ? c/denom : -((-c+denom-1)/denom);
        check(-6*D<=fixed && fixed<=(1LL<<31)-1);
        costs.push_back(int32_t(fixed));
    }
}

int main() {
    tabulate();
    residues();
    vector<Step> parts[12];
    size_t edges=0;
    for(int a=1;a<=11;++a) {
        parts[a]=grid(a);
        edges+=parts[a].size()*parts[a].size()*N;
    }
    costs.reserve(edges);
    for(int a=1;a<=11;++a) {
        for(auto& u:parts[a]) for(auto& v:parts[a]) rectangle(a,u,v);
        cout<<a<<" bins "<<parts[a].size()<<" accumulated edges "<<costs.size()<<endl;
    }
    check(edges==costs.size());
    // Implicit endpoints keep only one signed 32-bit integer per edge.
    vector<Z> f(N*J*J);
    auto scan=[&](bool verify) {
        size_t e=0,changes=0;
        for(int a=1;a<=11;++a) for(auto& u:parts[a]) for(auto& v:parts[a]) {
            int src=N*(u.i*J+v.j), dst=N*(u.j*J+v.i);
            for(int s=0;s<N;++s) {
                Z bound=f[dst+next_state[a][s]-1]+costs[e++];
                if(f[src+s]>bound) {
                    check(!verify && bound>=-6*D);
                    f[src+s]=bound;
                    ++changes;
                }
            }
        }
        check(e==costs.size());
        return changes;
    };
    for(int n=1;n<=100;++n) {
        auto changes=scan(false);
        cout<<"pass "<<n<<" changes "<<changes<<" least "<<*min_element(f.begin(),f.end())<<endl;
        if(!changes) break;
    }
    for(Z h:f) check(-6*D<=h && h<=0);
    scan(true);
    cout<<"verified "<<target<<"/4000 vertices "<<f.size()<<" edges "<<edges<<endl;
}
