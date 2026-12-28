// Independent length-eight computation. See Second.md for the argument.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <vector>
#include <string>
#include <utility>
using namespace std;
using ll = int64_t;
using I = array<ll,3>;
using Matrix = array<I,3>;
using String = array<int,8>;
using Z = uint32_t;
using Row = array<Z,3>;
using Poly = array<Row,10>;
using Numbers = array<Z,10>;

I reduced(I v) {
    ll g = gcd(v[0],gcd(v[1],v[2]));
    if (!g) return v;
    for (auto x:v) if (x) { if(x<0) g=-g; break; }
    for (ll &x:v) x/=g;
    return v;
}
Matrix shifted(Matrix a, int b) {
    for (int i=0;i<3;i++) a[i][i]-=b;
    return a;
}
Matrix product(const Matrix &a, const Matrix &b) {
    Matrix m{};
    for(int i=0;i<3;i++) for(int j=0;j<3;j++)
        for(int k=0;k<3;k++) m[i][j]+=a[i][k]*b[k][j];
    return m;
}
I projector(const Matrix &m, int b) {
    // b is the eigenvalue to annihilate besides 8.
    Matrix p = product(shifted(m,8),shifted(m,b));
    for(int j=0;j<3;j++) {
        I w = {p[0][j],p[1][j],p[2][j]};
        if(w!=I{}) return reduced(w);
    }
    abort();
}
ll det(const Matrix &m) {
    ll v=0;
    for(int i=0;i<3;i++)
        v+=m[0][i]*(m[1][(i+1)%3]*m[2][(i+2)%3]-
                    m[1][(i+2)%3]*m[2][(i+1)%3]);
    return v;
}
bool chosen(const Matrix &m, int trace) {
    if(m[0][0]+m[1][1]+m[2][2]!=trace || det(m)) return false;
    // A positive power detects primitivity. The exponent bound is 5 in dimension 3.
    Matrix t=product(m,m);
    t=product(product(t,t),m);
    for (I row:t) for(ll x:row) if(x==0) return false;
    array<int,3> p={0,1,2};
    while(next_permutation(p.begin(),p.end())) {
        Matrix y{};
        for(int i=0;i<3;i++) for(int j=0;j<3;j++) y[i][j]=m[p[i]][p[j]];
        if(y<m) return false;
    }
    return true;
}
int rank3(const Matrix &a) {
    if(det(a)) return 3;
    int rank=0;
    for(int i=0;i<3;i++) for(int j=0;j<3;j++) if(a[i][j]) {
        rank=1;
        for(int k=0;k<3;k++) for(int l=0;l<3;l++)
            if(a[i][j]*a[k][l]!=a[i][l]*a[k][j]) return 2;
    }
    return rank;
}
bool compatible(const Matrix &a,const I &k) {
    int r=rank3(a);
    for(int j=0;j<3;j++) {
        Matrix t=a;
        for(int i=0;i<3;i++) t[i][j]=k[i];
        if(rank3(t)>r) return false;
    }
    return true;
}

Z reciprocal(Z a) {
    assert(a&1U);
    Z result=1;
    for (int j=1;j<32;j++)
        if ((result*a)&(Z(1)<<j)) result+=Z(1)<<j;
    assert(a*result==1);
    return result;
}
Z choose(ll n,int k) {
    // Generalized binomial coefficients are formed before modular reduction.
    // |n| <= 8*100; the numerator before division is bounded by 810^10.
    assert(-800<=n && n<=800 && 0<=k && k<=10);
    __int128 t=1;
    for(int j=1;j<=k;j++) t=t*(n-j+1)/j;
    return Z(t);
}
inline void add(Row &v, Z n, const Row &u) {
    for (int i=0;i<3;i++) v[i]+=n*u[i];
}
inline Z dot3(const Row &v,const Row &u) {
    return v[0]*u[0]+v[1]*u[1]+v[2]*u[2];
}

struct Word {
    char digits[9]{};
    Poly B{}; // a row of B(w,1+Y)
    ll weight[8]{};
};
using Classes=map<I,vector<Word>>;
Classes partition(const vector<String> &words, const I &w) {
    Classes result;
    for(const auto &s:words) {
        Word a;
        int h=0;
        I signature{};
        for(int j=0;j<8;j++) {
            int c=s[j];
            a.digits[j]='0'+c;
            a.weight[j]=h;
            signature[c]+=(h%2==0 ? 1:-1);
            for(int i=0;i<10;i++) a.B[i][c]+=choose(h,i);
            h+=w[c];
        }
        result[signature].push_back(a);
    }
    return result;
}
struct Test {
    I w, K;
    Row R0;
    Row M[3];
    Poly Q;
    Numbers powers[10]{};
    int pivot=-1,anchor=-1;
    Z winv;
    Test(const Matrix &m,int beta) {
        w=projector(m,0);
        K=projector(m,beta);
        I p{};
        for(int i=0;i<3;i++) {
            assert(abs(w[i])<=100 && abs(K[i])<=100);
            assert((w[i]-K[i])%2==0);
            int j=(i+1)%3, k=(i+2)%3;
            p[i]=(w[j]*K[k]-w[k]*K[j])/2;
            if(p[i]%2) pivot=i;
            for(int t=0;t<3;t++) M[i][t]=Z(m[i][t]);
            for(int t=0;t<10;t++) Q[t][i]=choose(w[i],t+1);
        }
        assert(pivot>=0);
        for(int i=0;i<3;i++) {
            R0[i]=Z(p[i])*reciprocal(Z(p[pivot]));
            if(i!=pivot && w[i]%2) anchor=i;
        }
        assert(anchor>=0);
        winv=reciprocal(Z(w[anchor]));
        // [Y^j] ((1+Y)^beta - 1)^i by finite differences.
        for (int j=1;j<10;j++) for(int i=1;i<=j;i++)
            for(int u=0;u<=i;u++) powers[j][i]+=
                Z((i-u)%2 ? -1:1)*choose(i,u)*choose(beta*u,j);
    }
    inline int through9(const Word &a,const Word &b,const Word &c) const {
        Poly r,h;
        Numbers delta;
        r[0]=h[0]=R0;
        for (int j=1;j<=9;j++) {
            // Trial row kills Q to order j. Normalize its image to determine the next term.
            Z rhs=0;
            Row gj{}, next{};
            for(int i=0;i<j;i++) {
                rhs-=dot3(r[i],Q[j-i]);
                add(gj,powers[j][i],r[i]);
                add(next,h[i][0],a.B[j-i]);
                add(next,h[i][1],b.B[j-i]);
                add(next,h[i][2],c.B[j-i]);
                if(i) add(next,0U-delta[i],r[j-i]);
            }
            Z trial=rhs*winv*powers[j][j];
            add(next,trial,M[anchor]);
            for(int i=0;i<3;i++) add(next,gj[i],M[i]);
            Z normal=next[pivot];
            add(next,0U-normal,R0);
            if ((next[0]|next[1]|next[2])&7U) return j;
            for(int i=0;i<3;i++) r[j][i]=next[i]>>3;
            add(gj,powers[j][j],r[j]);
            h[j]=gj;
            // Replace the trial coefficient before it enters later degrees.
            delta[j]=normal-trial*M[anchor][pivot];
            for(int i=0;i<3;i++) delta[j]+=powers[j][j]*r[j][i]*M[i][pivot];
        }
        return 0;
    }
};

struct Point {
    int n;
    ll w;
    int coeff;
};
struct Form {
    ll x,y;
    bool operator<(const Form &f) const {return x!=f.x ? x<f.x : y<f.y;}
};
struct Orbit {
    uint64_t count=0;
    FILE *out;
    explicit Orbit(FILE *p):out(p){}
    static bool vanishes(const vector<Point> &p, Form f) {
        map<ll,int> sums;
        for (auto a:p) sums[f.x*a.n+f.y*a.w]+=a.coeff;
        for(auto entry:sums) if(entry.second) return false;
        return true;
    }
    void check(const Word &a,const Word &b,const Word &c,const I &w) {
        // On span(1,w), keep the two coordinates exactly.
        map<pair<int,ll>,int> terms;
        for(int i=0;i<8;i++) for(int j=0;j<8;j++) {
            int x=a.digits[i]-'0', y=b.digits[j]-'0';
            if(x==y) continue;
            int sg=(y-x+3)%3==1 ? 1:-1;
            for(int k=0;k<8;k++) if(c.digits[k]-'0'==3-x-y)
                terms[{i+j+k,a.weight[i]+b.weight[j]+c.weight[k]}]+=sg;
        }
        vector<Point> p;
        for(auto a:terms) if(a.second) p.push_back({a.first.first,a.first.second,a.second});
        if(p.size()<2) return;
        // A surviving monomial must have a partner after specialization.
        map<Form,int> lines;
        for(size_t j=1;j<p.size();j++) {
            ll x=p[0].w-p[j].w,y=p[j].n-p[0].n;
            if(!x || !y) continue; // eigenlines
            ll d=gcd(x,y); if(x<0) d=-d;
            lines[{x/d,y/d}]++;
        }
        for(auto z:lines) if(vanishes(p,z.first)) {
            I v;
            for(int i=0;i<3;i++) v[i]=z.first.x+z.first.y*w[i];
            v=reduced(v);
            fprintf(out,"%s %s %s %lld %lld %lld\n",a.digits,b.digits,c.digits,
                    (long long)v[0],(long long)v[1],(long long)v[2]);
            count++;
        }
    }
};
int main(int argc,char **argv) {
    if(argc!=4 || (string(argv[1])!="6" && string(argv[1])!="10")) {
        fprintf(stderr,"usage: Second TRACE NEW_TAYLOR_LIST NEW_ORBIT_LIST\n");
        return 1;
    }
    int trace=atoi(argv[1]), beta=trace-8;
    FILE *accepted=fopen(argv[2],"wx"), *solutions=fopen(argv[3],"wx");
    assert(accepted && solutions);
    Orbit orbit(solutions);
    map<I,vector<String>> words;
    for(int index=0;index<6561;index++) {
        int v=index;
        String word{};
        I row{};
        for(int &x:word) { x=v%3; v/=3; row[x]++; }
        words[row].push_back(word);
    }
    uint64_t matrix=0, parity=0, count=0, signed_image=0;
    uint64_t results[10]{};
    for(const auto &a:words) for(const auto &b:words) for(const auto &c:words) {
        Matrix m={a.first,b.first,c.first};
        if(!chosen(m,trace)) continue;
        matrix++;
        I w=projector(m,0), K=projector(m,beta);
        bool same=true;
        for(int i=0;i<3;i++) if((K[i]-w[i])%2) same=false;
        if(!same) continue;
        parity++;
        Test test(m,beta);
        Classes A=partition(a.second,w),B=partition(b.second,w),C=partition(c.second,w);
        for(auto &i:A) for(auto &j:B) for(auto &k:C) {
            uint64_t mult=uint64_t(i.second.size())*j.second.size()*k.second.size();
            count+=mult;
            if(!compatible({i.first,j.first,k.first},K)) continue;
            signed_image+=mult;
            for(const Word &s:i.second) for(const Word &t:j.second) for(const Word &u:k.second) {
                int stop=test.through9(s,t,u);
                results[stop]++;
                if(!stop) {
                    fprintf(accepted,"%s %s %s\n",s.digits,t.digits,u.digits);
                    orbit.check(s,t,u,w);
                }
            }
        }
    }
    int close1=fclose(accepted),close2=fclose(solutions);
    assert(!close1 && !close2);
    printf("trace %d   matrices %llu   parity %llu   ordered %llu   signed %llu\n",
        trace, (unsigned long long)matrix,(unsigned long long)parity,
        (unsigned long long)count,(unsigned long long)signed_image);
    printf("Taylor rejections, degrees 1 through 9:");
    for(int j=1;j<=9;j++) printf(" %llu",(unsigned long long)results[j]);
    printf("\nTaylor passes %llu   orbit pairs %llu\n",
        (unsigned long long)results[0],(unsigned long long)orbit.count);
}
