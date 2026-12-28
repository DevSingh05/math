// Independent subdivision test. Build with c++ -O3 -std=c++17.
// Standard input is AllCases.txt. The finite-field test overestimates
// rational equality. Emptiness therefore certifies the rational result.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
using namespace std;
using I = int64_t;
constexpr int N=24, prime=1000000007;
static int mod(I x) { x%=prime; return int(x<0 ? x+prime : x); }
static int inverse(int t) {
    I a=mod(t),b=1;
    for(int k=prime-2;k;k>>=1,a=a*a%prime) if(k&1)b=b*a%prime;
    assert(mod(t*b)==1); return int(b);
}
struct Test {
    int p[3], v[3], beta, first[4], n, M[3][3], ker[3], inv[N+1];
    int child[4*N], cost[N], height[N], value[N], letters[3][N], len[3];
    bool parity;
    void init() {
        first[0]=0; parity=true;
        for(int i=0;i<3;i++) {
            assert(1<=p[i] && p[i]<=15 && abs(v[i])<=9);
            first[i+1]=first[i]+p[i];
            if((v[i]-ker[i])%2)parity=false;
        }
        n=first[3]; assert(n<=N && abs(beta)==2);
        for(int i=0;i<3;i++){
            len[i]=0;
            for(int j=0;j<3;j++) {
                assert(M[i][j]>=0 && len[i]+M[i][j]<=N);
                fill_n(letters[i]+len[i],M[i][j],j);
                len[i]+=M[i][j];
            }
            auto apply=[&](int *w){return inner_product(M[i],M[i]+3,w,0);};
            assert(apply(p)==4*p[i] && apply(v)==beta*v[i] && apply(ker)==0);
        }
        for(int* w:{p,v,ker}) assert(gcd(w[0],gcd(w[1],w[2]))==1);
        for(int k=1, b=beta;k<=n;k++,b*=beta)inv[k]=inverse(b-1);
    }
    void expand(int i){
        int pos=4*first[i], prefix=0;
        for(int k=0;k<len[i];k++){
            int a=letters[i][k];
            for(int t=0;t<p[a];t++,pos++){
                child[pos]=first[a]+t;
                if((pos&3)==0)cost[pos>>2]=prefix;
            }
            prefix+=v[a];
        }
        assert(pos==4*first[i+1]);
    }
    // Each interior cut has one successor. Solve the modular equations
    // along disjoint paths, using the inverse of beta^k-1 at a k-cycle.
    // All these denominators are units since k <= 24 and |beta| = 2.
    void solve(){
        fill_n(height,n,-1);
        for(int i=0;i<3;i++)height[first[i]]=0;
        int stack[N];
        for(int i=0;i<n;i++)if(height[i]<0){
            int top=0, j=i;
            while(height[j]==-1){
                stack[top]=j; height[j]=-2-top++; j=child[4*j];
            }
            if(height[j]<0){
                int start=-2-height[j], u=0;
                for(int k=start;k<top;k++)u=mod(I(beta)*u+cost[stack[k]]);
                height[j]=mod(I(u)*inv[top-start]);
            }
            while(top){
                int t=stack[--top], w=cost[t]+height[child[4*t]];
                if(w&1)w+=prime;
                height[t]=mod(beta>0?w/2:-w/2);
            }
        }
        for(int i=0;i<3;i++)for(int k=first[i];k<first[i+1];k++){
            int end=k+1==first[i+1]?v[i]:height[k+1];
            value[k]=mod(end-height[k]);
        }
        for(int i=0;i<n;i++){
            I sum=0; for(int d=0;d<4;d++)sum+=value[child[4*i+d]];
            assert(mod(sum-I(beta)*value[i])==0);
        }
    }
    bool passes() {
        solve();
        // Symmetric bit relation, with the diagonal always absent.
        uint32_t link[N]={};
        for(int i=1;i<n;i++)for(int j=0;j<i;j++)if(value[i]==value[j]){
            link[i]|=1u<<j; link[j]|=1u<<i;
        }
        bool changed;
        do {
            changed=false;
            for(int i=0;i<n;i++){
                for(unsigned m=link[i]&((1u<<i)-1);m;m&=m-1){
                    int j=__builtin_ctz(m);
                    for(int d=0;d<4;d++)
                        if(!(link[child[4*i+d]] & (1u<<child[4*j+d]))){
                            link[i]&=~(1u<<j); link[j]&=~(1u<<i);
                            changed=true; break;
                        }
                }
            }
        } while(changed);
        return all_of(link,link+n,[](uint32_t x){return x==0;});
    }
    I enumerate(int i=0){
        if(i==3){
            ++visited;
            if(!passes()){
                cerr<<"Inconclusive ";
                for(int j=0;j<3;j++){
                    for(int k=0;k<len[j];k++)cerr<<letters[j][k];
                    cerr<<" ";
                }
                cerr<<"\n";
                return 1;
            }
            return 0;
        }
        I bad=0;
        do{expand(i);bad+=enumerate(i+1);}
        while(next_permutation(letters[i],letters[i]+len[i]));
        return bad;
    }
    // Verify actual calls in a separate enumeration counter.
    I visited=0;
};
struct Counts{I rows=0,orders=0,bad=0;};
int main(){
    Counts groups[16][2]{}, all;
    string s;
    while(getline(cin,s)){
        if(s.empty())continue;
        istringstream in(s); Test t{}; I expected;
        in>>expected;
        for(int& x:t.p)in>>x;
        for(auto& row:t.M)for(int& x:row)in>>x;
        in>>t.beta;
        for(int& x:t.v)in>>x;
        for(int& x:t.ker)in>>x;
        assert(in); string spare;assert(!(in>>spare));
        t.init();
        I bad=t.enumerate();
        assert(t.visited==expected);
        auto& group=groups[*max_element(t.p,t.p+3)][t.parity];
        for(Counts* c:{&all,&group}){c->rows++;c->orders+=t.visited;c->bad+=bad;}
    }
    cout<<"max_p parity matrices orders inconclusive\n";
    for(int i=1;i<=15;i++)for(int j=0;j<2;j++){
        auto c=groups[i][j];
        if(c.rows)cout<<i<<" "<<j<<" "<<c.rows<<" "<<c.orders<<" "<<c.bad<<"\n";
    }
    cout<<"Total "<<all.rows<<" "<<all.orders<<" "<<all.bad<<"\n";
    return all.bad>0;
}
