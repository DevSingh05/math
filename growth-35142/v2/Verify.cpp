// Exact certificate for the classical pattern 35142.
// Compile with c++ -std=c++17 -O3 Verify.cpp -o verify
// Run ./verify < Potentials.txt
// The raw updates adapt Frazier, Definition 3.6, Hexagon 2612.02247v1.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

using Score = __uint128_t;
using Word = uint64_t;
constexpr int K = 30;
constexpr int F = 2*(K+1)*(K+1);
static_assert(sizeof(Score)==16 && sizeof(unsigned)>=4);
struct State {
    int m = 1;
    int q[K+2]{};
    unsigned row[K+2]{};
    Score value = 0;
};
string digits(Score n) {
    if (!n) return "0";
    string s;
    while(n) { s+=char('0'+n%10); n/=10; }
    reverse(s.begin(),s.end());
    return s;
}
bool read(State& u) {
    string s;
    if(!(cin>>s>>u.m) || u.m<1 || u.m>K || s.empty() || s.size()>30) return false;
    for(char c:s) {
        if(c<'0'||c>'9')return false;
        u.value=u.value*10+(c-'0');
    }
    if(!u.value)return false;
    for(int d=1;d<u.m;d++){
        if(!(cin>>u.q[d]>>u.row[d]))return false;
        if(u.q[d] && (u.q[d]<=d || u.q[d]>u.m))return false;
        if(u.row[d]>=(1u<<d))return false;
    }
    return true;
}
State advanceState(const State& a, int s, int left, int right) {
    int h=left+right-1,z=s+left;
    State b;
    b.m=a.m+h;
    auto delta=[=](int d){return d<=s ? d : d+h;};
    auto parent=[=](int j){return j<s ? j : j<s+left+right ? s : j-h;};
    for(int j=1;j<b.m;j++)for(int i=0;i<j;i++)
        if((a.row[parent(j)]>>parent(i))&1u)b.row[j]|=1u<<i;
    for(int d=1;d<a.m;d++){
        int i=delta(d),j=delta(a.q[d]);
        if(0<i && i<j)b.q[i]=max(b.q[i],j);
        if(d>s && z<i && i<j)
            for(int k=i;k<j;k++)b.row[k]|=(1u<<i)-(1u<<z);
        if(d<z)b.q[d]=max(b.q[d],z);
    }
    return b;
}

bool covers(const State& c, const State& b) {
    if(c.m!=b.m) return false;
    for(int i=1;i<b.m;i++)
        if(c.q[i]<b.q[i] || (b.row[i]&~c.row[i]))return false;
    return true;
}
int feature(int d,int j,bool bit){return 2*((K+1)*d+j)+int(bit);}
struct Group {
    vector<State> states;
    vector<Word> hits[F];
    int weight[F]{};
    void build() {
        for(auto& h:hits)h.resize((states.size()+63)/64);
        for(size_t i=0;i<states.size();i++){
            auto mark=[&](int k){hits[k][i/64]|=Word(1)<<(i%64);weight[k]++;};
            const State& a=states[i];
            for(int d=1;d<a.m;d++){
                for(int j=d+1;j<=a.q[d];j++)mark(feature(d,j,false));
                for(int j=0;j<d;j++)if((a.row[d]>>j)&1u)mark(feature(d,j,true));
            }
        }
    }
    // Bit sets accelerate the search. Every positive answer is checked directly.
    Score best(const State& b) const {
        if(states.empty()) return 0;
        int required[F],n=0;
        for(int d=1;d<b.m;d++){
            if(b.q[d])required[n++]=feature(d,b.q[d],false);
            for(unsigned x=b.row[d];x;x&=x-1)
                required[n++]=feature(d,__builtin_ctz(x),true);
        }
        if(!n) return covers(states[0],b)?states[0].value:0;
        for(int j=0;j<min(3,n);j++){
            int k=j;
            for(int i=j+1;i<n;i++)if(weight[required[i]]<weight[required[k]])k=i;
            swap(required[j],required[k]);
            if(!weight[required[j]]) return 0;
        }
        for(size_t g=0;g<hits[0].size();g++){
            Word x=hits[required[0]][g];
            for(int j=1;x && j<n;j++)x&=hits[required[j]][g];
            if(x){
                const State& a=states.at(64*g+__builtin_ctzll(x));
                return covers(a,b)?a.value:0;
            }
        }
        return 0;
    }
};
Group groups[K+1];
int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int n;
    if(!(cin>>n)||n<1||n>1000000)return 1;
    Score previous=Score(-1);
    int width=0;
    for(int i=0;i<n;++i){
        State a;
        if(!read(a)||a.value>previous)return 1;
        previous=a.value;
        groups[a.m].states.push_back(a);
        width=max(width,a.m);
    }
    string extra;
    if(cin>>extra || groups[1].states.size()!=1)return 1;
    for(auto& g:groups)g.build();
    cout<<"States "<<n<<" width "<<width<<" root "<<digits(groups[1].states[0].value)<<"\n";
    Score slack=Score(-1);
    uint64_t used=0,tested=0;
    for(const Group& g:groups)for(const State& a:g.states){
        Score sum=0;
        for(int s=0;s<a.m;s++)if(!a.row[s])
            for(int left=0;left<=1;left++)for(int right=0;right<=1;right++){
                int m=a.m+left+right-1;
                if(m<1 || m>width)continue;
                State b=advanceState(a,s,left,right);
                Score u=groups[m].best(b);
                sum+=u;
                tested++;used+=(u>0);
            }
        if(16*sum<195*a.value){
            cout<<"FAIL at width "<<a.m<<" with "<<digits(sum)<<" / "<<digits(a.value)<<"\n";
            return 2;
        }
        slack=min(slack,16*sum-195*a.value);
    }
    cout<<"Moves "<<tested<<" retained "<<used<<"\nMinimum scaled slack "<<digits(slack)<<"\nPASS\n";
}
