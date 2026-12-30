// Exact certificate for L(25314) >= 45/4. No input files.
// c++ -O3 -std=c++17 Check25314.cpp -o check25314
// The insertion and dominance rules adapt Z. Frazier, Hexagon 2612.02247v1,
// Definitions 3.4 and 4.1. See Growth.tex for truncation and edge weights.
#include <algorithm>
#include <climits>
#include <cstdio>
#include <cstring>
#include <unordered_map>
#include <vector>

using namespace std;
using Byte = unsigned char;
using Word = unsigned long long;
using Wide = __uint128_t;
static_assert(CHAR_BIT == 8 && sizeof(Word) == 8 && sizeof(Wide) == 16);
static_assert(INT_MAX >= 2147483647);

constexpr int width = 19, budget = 19, inf = 25;
static_assert(width + 1 < inf);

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

    int truncate() {
        int cost = 0, k = 1;
        for (int j = 1; j < m && j < width; ++j) {
            cost += 1 + (p[j] == inf || p[j] != p[j-1])
                      + (t[j] != inf && t[j] != t[j-1]);
            if (cost > budget) break;
            k = j + 1;
        }
        int e = m - k;
        m = k;
        for (int a = 0; a < k; ++a) if (t[a] >= k) t[a] = inf;
        return e;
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
    vector<State> states;
    unordered_map<State, int, Hash> index;
    auto add = [&](const State& u) {
        auto [it, fresh] = index.emplace(u, static_cast<int>(states.size()));
        if (fresh) states.push_back(u);
        return it->second;
    };
    State start;
    start.p[0] = start.t[0] = inf;
    add(start);

    vector<int> edges, offset;
    int counts[4]{};
    for (size_t i = 0; i < states.size(); ++i) {
        State a = states[i];  // add may reallocate states.
        offset.push_back(static_cast<int>(edges.size()));
        int limit = min<int>(a.m, *min_element(a.t, a.t + a.m));
        for (int s = 0; s < limit; ++s) {
            for (int op = 0; op < 4; ++op) {
                if (op == 0 && a.m == 1) continue;
                State b = a.insert(s, op & 1, op >> 1);
                int e = b.truncate();
                if (e > 3) continue;
                edges.push_back(4*add(b) + e);
                ++counts[e];
            }
        }
        if (states.size() > 1000000) return 1;
    }
    offset.push_back(static_cast<int>(edges.size()));
    int n = static_cast<int>(states.size());
    printf("States %d edges %zu\n", n, edges.size());
    printf("By exponent %d %d %d %d\n", counts[0], counts[1], counts[2], counts[3]);
    if (n != 652668 || edges.size() != 20342293) return 1;

    // Integer weights 10^6 (11/100)^e and divisor 10^6 (45/4).
    constexpr Word weight[4] = {1000000, 110000, 12100, 1331};
    constexpr Word divisor = 11250000;
    vector<Word> v(n, 10000000000ULL), next(n);
    for (int step = 1; step <= 444; ++step) {
        int violations = 0;
        for (int i = 0; i < n; ++i) {
            Wide sum = 0;
            for (int j = offset[i]; j < offset[i+1]; ++j) {
                int code = edges[j];
                sum += Wide(weight[code % 4]) * v[code / 4];
            }
            Wide q = sum / divisor;
            if (q >= (Wide(1) << 64)) return 2;
            next[i] = static_cast<Word>(q);
            if (next[i] < v[i]) ++violations;
        }
        if (step == 444) {
            auto [lo, hi] = minmax_element(v.begin(), v.end());
            printf("v443 min %llu max %llu\n", *lo, *hi);
            printf("Root %llu -> %llu violations %d\n", v[0], next[0], violations);
            if (violations || !v[0]) return 3;
        }
        v.swap(next);
    }
    puts("PASS");
}
