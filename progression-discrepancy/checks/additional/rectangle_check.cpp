#define main graph_program
#include "../Chords.cpp"
#undef main
#include <cmath>
#include <random>
#include <iomanip>
using Ld=long double;
constexpr Ld pi=3.141592653589793238462643383279502884L;
Ld wave(Ld R){
    Ld c[18]={1};
    c[1]=cosl(2*pi/(24*R));
    for(int i=2;i<=17;++i)c[i]=2*c[1]*c[i-1]-c[i-2];
    Ld z=10000;
    for(auto& x:coeff)z+=x[2]*(c[x[0]]+c[x[1]]-c[x[0]+x[1]]-1);
    return z/10000;
}
int main(){
    gen_table();
    for(int p=0;p<6;p++)for(int q=0;q<6;q++)
        if(gcd(gcd(p,q),6)==1 && 6*p+q <= 6*((6-p)%6)+(6-q)%6){
            idx[p][q]=idx[(6-p)%6][(6-q)%6]=int(states.size());
            states.push_back({p,q});
        }
    mt19937 r(101);
    Ld margin=100;
    long long checks=0;
    for(int a=1;a<=11;++a){
        auto grid=listparts(a);
        for(int sample=0;sample<80;sample++){
            const auto &u=grid[r()%grid.size()], &v=grid[r()%grid.size()];
            edges.clear();
            add(a,u,v);
            for(int i=0;i<=4;i++){
                Ld x=(u.lo+(i==4?.5L:i%2)*u.w)/D;
                Ld y=(v.lo+(i==4?.5L:i/2)*v.w)/D;
                Ld vals[12]={};
                for(int b=0;b<=18;++b){
                    for(int m=1;m<=(b?b*a-1:18);++m){
                        Ld R=(a+x+y)/((m+b*x)*fabsl(b*(a+y)-m));
                        Ld hz=wave(R);
                        for(int j=0;j<12;++j){
                            auto [p,q]=states[j];
                            int k=(p*b+q*m)%6;
                            vals[j]+=R*R*(wt[k]/2000.L)*((k==1||k==5)?hz:1);
                        }
                    }
                }
                for(int j=0;j<12;++j){
                    Ld exact=vals[j]-3.432L*(logl(a+x)+logl(a+y));
                    margin=min(margin,exact-edges[j].cost/(Ld)D);
                    check(exact+1e-10L>=edges[j].cost/(Ld)D);
                    ++checks;
                }
            }
        }
    }
    cout<<checks<<" sampled costs; smallest observed excess "<<setprecision(15)<<margin<<endl;
}
