// Backward potential check for the two clocks. C++17 with signed 128-bit integers.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using Z = int64_t;
using Wide = __int128_t;
constexpr int J=347, Q=1<<17, N=24, K=18;
constexpr Z D=1<<19, M=1000000, P=1000000000000LL, target=6842;
void check(bool ok) { if(!ok) throw runtime_error("inequality failed"); }
Z up(Z n,Z d) { check(n>=0 && d>0); return (n+d-1)/d; }

// H in the cosine basis. Reflect to [0, pi/2] and evaluate by Horner's rule.
int block[18][Q];
void tabulate() {
    constexpr Z beta[]={2539,1220,2038,1807,1340,1204,-96,1150,890,
                         469,-389,1185,-425,-450,-427,-894,-18,-1143};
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
    for(int j=0;j<Q;++j) {
        Z total=0;
        for(int k=0;k<=17;++k) {
            int i=k*j%Q;
            total+=beta[k]*cosine[min(i,Q-i)];
        }
        check(total>0);
        block[0][j]=int(total/(10000*P/M)-2);
        check(block[0][j]>=M/200 && block[0][j]<=3*M/2);
    }
    for(int k=1;k<=17;++k) for(int j=0;j<Q;++j)
        block[k][j]=min(block[k-1][j],block[k-1][(j+(1<<(k-1)))%Q]);
    cout<<"minimum "<<block[17][0]<<" guard 2"<<endl;
}
Z envelope(Z lo,Z hi,Z clock) {
    Z a=D*Q/(clock*hi), b=up(D*Q,clock*lo);
    Z n=min<Z>(Q,b-a+1);
    int k=63-__builtin_clzll(n);
    return min(block[k][a%Q],block[k][(b+1-(1<<k))%Q]);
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
vector<Step> grid(Z a) {
    vector<Step> list;
    for(int i=0;i<J;++i) for(int j=0;j<J;++j) {
        if((a*J+i)*j>J*J || (a*J+i+1)*(j+1)<J*J) continue;
        Z l=max(D*i/J,D*J/(j+1)-a*D);
        Z h=up(D*(i+1),J);
        if(j) h=min(h,up(D*J,j)-a*D);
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
// Store the three clock contributions separately until after summation.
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
    Triple plain, first, second;
    void mix(int k, Triple sums[N]) const {
        Triple w[13]{};
        w[1].combine(1367*998,first); w[1].combine(1367*2,second);
        w[2].combine(762*954,plain);  w[2].combine(762*46,first);
        w[3].combine(1070*945,plain); w[3].combine(1070*55,first);
        w[4].combine(915*1000,plain);
        w[6].combine(520*1000,plain);
        w[12].combine(518*1000,plain);
        for(int s=0;s<N;++s) sums[s].append(w[choice[k][s]]);
    }
};

vector<int32_t> costs;
void rectangle(Z a,const Step& u,const Step& v) {
    Bucket inc[B]{}, dec[B]{};
    for(Z b=0;b<=K;++b) for(Z m=1;m<=(b ? b*a-1 : K);++m) {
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
        k.first.add(envelope(lo,hi,24),x,y,z);
        k.second.add(envelope(lo,hi,6),x,y,z);
    }
    Triple rising[N]{}, falling[N]{};
    for(int k=0;k<B;++k) {
        if(inc[k].plain.base) inc[k].mix(k,rising);
        if(dec[k].plain.base) dec[k].mix(k,falling);
    }
    constexpr Z denom=2*1000*1000*M*D, logscale=target*1000*M*D;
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
    cout<<"verified "<<target<<"/1000 vertices "<<f.size()<<" edges "<<edges<<endl;
}
