// Independent backward verification of the corrected continued-fraction graph.
// Twelve states modulo simultaneous sign. Direct ratios, exponential test for logs,
// reflected cosine series on a quarter period, and integer arithmetic.
#include <algorithm>
#include <cassert>
#include <vector>
#include <numeric>
#include <iostream>
#include <array>
using namespace std;
using Z=long long;
using W=__int128_t;
constexpr Z D=800000, M=1000000, Q=131072, J=321;
constexpr Z coeff=6864;
constexpr Z weights[]={399,1474,772,1109,772,1474};
Z ceildiv(Z a,Z b){assert(a>=0&&b>0);return (a+b-1)/b;}
Z cosines[Q/2+1];
int blocks[18][Q];
void tabulate(){
    constexpr Z P=1000000000000LL;
    for(Z j=0;j<=Q/2;++j){
        Z m=min(j,Q/2-j);
        Z t=6283185307179LL*m/Q;
        Z y=(W)t*t/P;
        Z z=P;
        for(Z k=16;k>=1;--k){
            z=P-(W)z*y/(P*(2*k)*(2*k-1));
            assert(0<=z && z<=P);
        }
        if(j>Q/4)z=-z;
        cosines[j]=z;
    }
    constexpr Z beta[]={2539,1220,2038,1807,1340,1204,-96,1150,890,469,-389,1185,-425,-450,-427,-894,-18,-1143};
    for(Z j=0;j<Q;j++){
        Z total=0;
        for(Z k=0;k<=17;k++){
            Z a=k*j%Q;
            total+=beta[k]*cosines[min(a,Q-a)];
        }
        blocks[0][j]=total/(P*10000/M)-2;
        assert(blocks[0][j]>=M/200&&blocks[0][j]<=3*M/2);
    }
    for(int k=1;k<=17;k++)for(int j=0;j<Q;j++)
        blocks[k][j]=min(blocks[k-1][j],blocks[k-1][(j+(1<<(k-1)))%Q]);
    cout<<"minimum "<<blocks[17][0]<<endl;
}
Z envelope(Z rlo,Z rhi){
    assert(0<rlo && rlo<=rhi);
    Z a=Q*D/(24*rhi),b=ceildiv(Q*D,24*rlo);
    Z n=min(Q,b+1-a);
    int k=63-__builtin_clzll(n);
    return min(blocks[k][a%Q],blocks[k][(b+1-(1LL<<k))%Q]);
}
Z logupper(Z arg){
    constexpr Z P=1000000000000LL;
    Z l=-1,r=D*3;
    auto test=[&](Z x){
        Z term=P,total=term;
        for(Z i=1;i<=24;++i){
            term=(W)term*x/(D*i); total+=term;
        }
        return (W)total*D>=(W)arg*P;
    };
    assert(test(r));
    while(r-l>1){
        Z mid=(r+l)/2;
        if(test(mid))r=mid;
        else l=mid;
    }
    return r;
}
struct Step{Z from,to,lo,hi,w,fine,extra;};
vector<Step> grid(Z a){
    vector<Step> list;
    for(Z i=0;i<J;++i){
        for(Z j=0;j<J;++j){
            if((a*J+i)*(j)>J*J || (a*J+i+1)*(j+1)<J*J)continue;
            Z l=max(D*i/J,D*J/(j+1)-a*D);
            Z h=ceildiv(D*(i+1),J);
            if(j)h=min(h,ceildiv(D*J,j)-a*D);
            assert(l>=0&&h<=D&&h>=l);
            list.push_back({i,j,l,h,h-l,logupper(a*D+h),(h-l)*D/(a*D+h)});
        }
    }
    return list;
}
struct Acc {
    W base=0,rise[2]={0,0},fall[2]={0,0};
    void collect(Z k,Z lo,Z du,Z dw,bool inc){
        base+=(W)k*lo*lo;
        W *s=inc?rise:fall;
        s[0]+=(W)2*lo*k*du;
        s[1]+=(W)2*lo*k*dw;
    }
    void merge(Z k,const Acc& src){
        base+=k*src.base;
        for(int i=0;i<=1;i++){
            rise[i]+=k*src.rise[i];
            fall[i]+=k*src.fall[i];
        }
    }
};
struct Arc{int s,t;Z cost;};
vector<Arc> graph;
int lookup[6][6];
vector<pair<int,int>> states;
int indexof(Z p,Z q,Z i,Z j){
    assert(lookup[p][q]>0);
    return (lookup[p][q]-1)*J*J+i*J+j;
}
void rectangle(Z a,Step u,Step v){
    Acc sums[36][2]{};
    for(Z b=0;b<=18;++b){
        for(Z m=1;m<=(b?b*a-1:18);++m){
            Z lower, upper,du,dv;
            if(!b){
                lower=(a*D+u.lo+v.lo)/(m*m);
                upper=ceildiv(a*D+u.hi+v.hi,m*m);
                du=dv=D*D/(m*m);
            }else{
                Z A=m*D+b*u.hi,B=(b*a-m)*D+b*v.hi;
                lower=D*D*(a*D+u.hi+v.hi)/(A*B);
                upper=ceildiv(D*D*(a*D+u.lo+v.lo),(m*D+b*u.lo)*((a*b-m)*D+b*v.lo));
                du=D*D/A;du*=du;
                dv=D*D/B;dv*=dv;
            }
            auto& block=sums[6*(b%6)+m%6];
            block[0].collect(M,lower,du,dv,!b);
            block[1].collect(envelope(lower,upper),lower,du,dv,!b);
        }
    }
    for(auto [p,q]:states){
        Acc total;
        for(int h=0;h<36;h++){
            int r=((h/6)*p+(h%6)*q)%6;
            total.merge(weights[r],sums[h][r==1||r==5]);
        }
        W cost=total.base-(W)coeff*M*D*(u.fine+v.fine);
        for(int i=0;i<=1;i++){
            Step z=i?v:u;
            W up=total.rise[i]*z.w/(D*D);
            W down=total.fall[i]*z.w/(D*D)+(W)coeff*M*D*z.extra;
            cost+=min(up,down);
        }
        constexpr Z denom=2*1000*M*D;
        Z fixed=cost>=0?cost/denom:-((-cost+denom-1)/denom);
        graph.push_back({indexof(p,q,u.from,v.to),indexof(q,(p+a*q)%6,u.to,v.from),fixed});
    }
}
int main(){
    tabulate();
    for(int p=0;p<6;++p)for(int q=0;q<6;++q)
        if(gcd(gcd(p,q),6)==1 && !lookup[p][q]){
            states.emplace_back(p,q);lookup[p][q]=lookup[(6-p)%6][(6-q)%6]=states.size();
        }
    assert(states.size()==12);
    graph.reserve(165*J*J);
    for(int a=1;a<=11;a++){
        auto g=grid(a);
        for(auto s:g)for(auto t:g)rectangle(a,s,t);
        cout<<a<<" "<<g.size()<<" "<<graph.size()<<endl;
    }
    vector<Z> f(states.size()*J*J,0);
    for(int n=0;n<100;++n){
        int changes=0;
        for(auto e:graph){
            if(f[e.s]>e.cost+f[e.t]){
                f[e.s]=e.cost+f[e.t]; ++changes;
            }
        }
        Z least=*min_element(f.begin(),f.end());
        cout<<"pass "<<n+1<<" changes "<<changes<<" least "<<least<<endl;
        assert(least>=-6*D);
        if(!changes)break;
    }
    for(auto x:f)assert(-6*D<=x && x<=0);
    for(auto e:graph)assert(f[e.s]-f[e.t]<=e.cost);
    cout<<"verified "<<coeff<<"/1000 "<<f.size()<<" vertices "<<graph.size()<<" edges"<<endl;
}
