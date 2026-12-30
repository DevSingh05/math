// Integer certificate for classical 25314 avoidance via grouped completions.
// Build with c++ -std=c++17 -O3 CheckGroups.cpp -o verify
// The insertion and dominance rules adapt Frazier, Hexagon 2612.02247v1,
// Definitions 3.4 and 4.1, as in the two earlier editions.
#include <array>
#include <algorithm>
#include <climits>
#include <cstdio>
#include <cstring>
#include <cstdlib>
#include <unordered_map>
#include <vector>

using namespace std;
using Byte = unsigned char;
using Word = unsigned long long;
using Wide = __uint128_t;
static_assert(CHAR_BIT == 8 && sizeof(Word) == 8 && sizeof(Wide) == 16);
static_assert(INT_MAX >= 2147483647);

constexpr int width = 23, budget = 30, inf = 26, steps = 472;
// Target numerator / denominator, reduced. Integer arithmetic throughout.
constexpr Word numerator = 1167, denominator = 100;
constexpr Word scale = 1000000000ULL;
static_assert(scale % denominator == 0);
static_assert(width + 1 < inf);

namespace filling {
using Poly = array<Word, 7>;
constexpr Word scale = 10000000000000000ULL;
constexpr int bound = 13;

Word simple[bound+1][bound+1]{};
int p[bound];

void visit(int n, int pos, unsigned remaining) {
    if (remaining == 0) {
        int r = 1;
        while (r<n && p[r-1] < p[r]) ++r;
        ++simple[n][r];
        return;
    }
    unsigned allowed = remaining;
    // Values are 0,...,n-1. Adjacent consecutive values give an interval.
    if (pos) allowed &= ~((5u << p[pos-1]) >> 1);
    while (allowed) {
        int val = __builtin_ctz(allowed);
        allowed &= allowed-1;
        int lo = val, hi = val;
        bool ok = true;
        for (int j=pos-1; j>=0; --j) {
            lo=min(lo,p[j]); hi=max(hi,p[j]);
            if (hi-lo == pos-j && pos-j<n-1) { ok=false; break; }
        }
        if (!ok) continue;
        // Any new occurrence ends at val in rank 4. For each possible rank 3
        // choose the smallest available rank 1 to the right and scan left.
        int mn = n;
        for (int k=pos-1; k>=2 && ok; --k) {
            if (p[k]<val && mn<p[k]) {
                bool larger = false;
                for (int j=k-1; j>=0; --j) {
                    if (p[j]>val) larger=true;
                    if (larger && mn<p[j] && p[j]<p[k]) { ok=false; break; }
                }
            }
            mn=min(mn,p[k]);
        }
        if (!ok) continue;
        p[pos]=val;
        visit(n,pos+1,remaining^(1u<<val));
    }
}
Word keep(Wide n) {
    if (n > 2*scale) abort();
    return Word(n);
}
Poly mul(const Poly& a, const Poly& b) {
    Poly v{};
    for (int i=0; i<7; ++i) {
        Wide sum=0;
        for (int j=0; j<=i; ++j) sum+=Wide(a[j])*b[i-j];
        v[i]=keep(sum/scale);
    }
    return v;
}
// With P = scale, store each coefficient in units of 1/P. Round down
// throughout. The returned coefficients are in units of 1/1000000.
Poly weights() {
    constexpr int m = bound;
    constexpr Word num = numerator, den = denominator;
    Word x=Word(Wide(scale)*den/num);
    Word a=0;
    Word powers[bound+1]{};
    for (int step=0; step<=100; ++step) {
        powers[0]=scale;
        for (int n=1; n<=m; ++n)
            powers[n]=keep(Wide(powers[n-1])*a/scale);
        if (step==100) break;
        Wide sum=x+Wide(2)*a*a/(scale+a);
        for (int n=4; n<=m; ++n)
            for (int r=1; r<n; ++r)
                sum+=Wide(simple[n][r])*powers[n];
        a=keep(sum);
    }
    // Coefficients of x + a T/(1+a) + S(T,a), as a polynomial in T.
    Wide d[bound+1]{};
    d[0]=x;
    d[1]=Wide(a)*scale/(scale+a);
    for (int n=4; n<=m; ++n)
        for (int r=1; r<n; ++r)
            d[r]+=Wide(simple[n][r])*powers[n-r];
    Poly g{};
    for (int step=0; step<100; ++step) {
        Poly t=g;
        for (int j=1; j<7; ++j) t[j]=keep(g[j]+g[j-1]);
        // Horner evaluation at T = (1+y)g modulo y^7.
        Poly v{};
        for (int r=m; r>=0; --r) {
            v=mul(v,t);
            v[0]=keep(d[r]+v[0]);
        }
        t[0]=keep(t[0]+scale);
        g=mul(v,t);
    }
    for (Word& value : g) value /= scale/1000000;
    return g;
}
} // namespace filling

struct State {
    int m = 1;
    Byte p[inf]{}, t[inf]{};  // Thresholds, live only at 0,...,m-1.

    bool operator==(const State& other) const {
        return m == other.m && !memcmp(p, other.p, m) && !memcmp(t, other.t, m);
    }

    State insert(int s, int left, int right) const {
        int h = left + right - 1, z = s + left;
        State u;
        u.m = m + h;
        fill_n(u.p, u.m, inf);
        fill_n(u.t, u.m, inf);
        auto delta = [=](int d) { return d == inf || d <= s ? d : d + h; };

        for (int d = 1; d < m; ++d) {
            int b = delta(d), c = delta(p[d]);
            // Closing the rightmost slot can send b to the suffix boundary.
            if (c < b && b < u.m) u.p[b] = min<int>(u.p[b], c);
            if (d > s) {
                if (z < b) u.p[b] = min<int>(u.p[b], z);
                for (int a = c; a < z; ++a) u.t[a] = min<int>(u.t[a], b);
            }
        }
        for (int k = 0; k < u.m; ++k) {
            int parent = k < s ? k : (k < s + left + right ? s : k - h);
            u.t[k] = min<int>(u.t[k], delta(t[parent]));
        }

        // Propagate triple thresholds leftward. Then skip covered pairs.
        for (int b = u.m - 1; b > 0; --b) {
            int d = u.t[b];
            if (d != inf)
                for (int a = u.p[d]; a < b; ++a) u.t[a] = min<int>(u.t[a], d);
        }
        for (int d = 1; d < u.m; ++d) {
            while (u.p[d] < d && u.t[u.p[d]] <= d) ++u.p[d];
            if (u.p[d] >= d) u.p[d] = inf;
        }
        return u;
    }

    // Low bit j-1 marks the end of a group after the j-th deferred slot.
    // Return -1 to reject a move.
    int cut() {
        int cost = 7*(m > 1 && p[1] == 0) + 8*(t[0] != inf);
        int k = 1;
        for (int j = 1; j < m && j < width; ++j) {
            cost += 1 + (p[j] == inf || p[j] != p[j-1])
                    + (t[j] != inf && t[j] != t[j-1])
                    + 3*(p[j] == j-1 && p[j-1] != inf)
                    + 3*(p[j] == inf && t[j-1] <= j);
            if (cost > budget) break;
            k = j + 1;
        }
        if (k < m)
            while (k > 1 && m-k < 4 && t[k-1] == inf) --k;
        if (m-k > 7) return -1;
        int code = 0;
        for (int a = k; a < m; ++a)
            if (t[a] != inf || a+1 == m) code |= 1 << (a-k);
        m = k;
        for (int a = 0; a < k; ++a) if (t[a] >= k) t[a] = inf;
        return code;
    }
};

struct Hash {
    size_t operator()(const State& u) const {
        size_t v = u.m;
        for (int a = 0; a < u.m; ++a) v = 10007*v + 32*u.p[a] + u.t[a];
        return v * 11400714819323198485ULL;
    }
};

int main() {
    for (int n = 4; n <= filling::bound; ++n)
        filling::visit(n, 0, (1u << n) - 1);
    const auto q = filling::weights();
    constexpr filling::Poly expected{106778, 28490, 10521, 4585, 2205, 1131, 606};
    for (int j = 1; j <= 7; ++j) printf("q[%d] = %llu\n", j, q[j-1]);
    if (q != expected) return 1;
    fflush(stdout);

    Word weight[128]{};
    for (int h = 0; h < 128; ++h) {
        weight[h] = scale;
        int prev = 0;
        for (int j = 1; j <= 7; ++j) if (h & (1 << (j-1))) {
            weight[h] = weight[h]*q[j-prev-1]/1000000;
            prev = j;
        }
    }
    vector<State> states; states.reserve(3190578);
    unordered_map<State, int, Hash> index; index.reserve(3190578);
    auto add = [&](const State& u) {
        auto [it, fresh] = index.emplace(u, static_cast<int>(states.size()));
        if (fresh) states.push_back(u);
        return it->second;
    };
    State start;
    start.p[0] = start.t[0] = inf;
    add(start);

    vector<int> edges, offset;
    edges.reserve(157522358);
    offset.reserve(3190579);

    for (size_t i = 0; i < states.size(); ++i) {
        State a = states[i];  // add may reallocate states.
        offset.push_back(static_cast<int>(edges.size()));
        int limit = min<int>(a.m, *min_element(a.t, a.t + a.m));
        for (int s = 0; s < limit; ++s) {
            for (int op = 0; op < 4; ++op) {
                if (op == 0 && a.m == 1) continue;
                State b = a.insert(s, op & 1, op >> 1);
                int e = b.cut();
                if (e < 0) continue;
                edges.push_back(128*add(b) + e);
            }
        }
        if (states.size() > 4000000) return 1;
    }
    offset.push_back(static_cast<int>(edges.size()));
    int n = static_cast<int>(states.size());
    printf("States %d edges %zu\n", n, edges.size());
    if (n != 3190578 || edges.size() != 157522358) return 1;
    const Word divisor = (scale / denominator)*numerator;
    vector<Wide> v(n, 1000000000000ULL), next(n);
    for (int step = 1; step <= steps; ++step) {
        int violations = 0;
        for (int i = 0; i < n; ++i) {
            Wide sum = 0;
            for (int j = offset[i]; j < offset[i+1]; ++j) {
                int code = edges[j];
                sum += weight[code % 128]*v[code / 128];
            }
            Wide value = sum / divisor;
            if (value >= (Wide(1) << 90)) return 2;
            next[i] = value;
            if (next[i] < v[i]) ++violations;
        }
        if (step == steps) {
            if (v[0] >= (Wide(1) << 64) || next[0] >= (Wide(1) << 64)) return 3;
            printf("Step %d root %llu to %llu violations %d\n", step,
                   static_cast<Word>(v[0]), static_cast<Word>(next[0]), violations);
            if (violations || v[0] != 7697307105029ULL || next[0] != 7699127950282ULL)
                return 3;
        }
        v.swap(next);
    }
    puts("PASS");
}
