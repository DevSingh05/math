// Integer certificate for classical 25314 avoidance via grouped completions.
// Build with c++ -std=c++17 -O3 CheckGroups.cpp -o verify
// The insertion and dominance rules adapt Frazier, Hexagon 2612.02247v1,
// Definitions 3.4 and 4.1, as in Singh's first paper on 25314.
#include <array>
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

constexpr int width = 23, budget = 30, inf = 26, steps = 315;
// Target numerator / denominator, reduced. Integer arithmetic throughout.
constexpr Word numerator = 583, denominator = 50;
constexpr Word scale = 1000000000ULL;
static_assert(numerator <= 600 && denominator <= 60);
static_assert(scale % denominator == 0);
static_assert(sizeof(int) >= 4);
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


// Count allowed fillings by length and number of nonempty chunks.
Word counts[12][8]{};
void enumerate() {
    for (int n = 1; n <= 11; ++n) {
        int p[11];
        for (int i = 0; i < n; ++i) p[i] = i;
        do {
            // For candidate positions b,d of ranks 5,1 find the smallest
            // possible rank-2 value and the largest possible rank-4 value.
            bool ok = true;
            for (int b = 1; b < n-3 && ok; ++b) {
                for (int d = b+2; d < n-1 && ok; ++d) {
                    int lo = n, hi = -1;
                    for (int i = 0; i < b; ++i)
                        if (p[i] > p[d]) lo = min(lo, p[i]);
                    for (int i = d+1; i < n; ++i)
                        if (p[i] < p[b]) hi = max(hi, p[i]);
                    for (int i = b+1; i < d; ++i)
                        if (lo < p[i] && p[i] < hi) ok = false;
                }
            }
            if (!ok) continue;
            // A cut is forbidden if it splits any 312 after the 1.
            int cuts = 0;
            for (int j = 1; j < n; ++j) {
                bool safe = true;
                for (int i = j; i < n && safe; ++i) {
                    bool larger = false;
                    for (int h = 0; h < j; ++h) {
                        if (p[h] > p[i]) larger = true;
                        if (larger && p[h] < p[i]) { safe = false; break; }
                    }
                }
                cuts += safe;
            }
            Word choose = 1;
            for (int j = 0; j <= cuts && j < 7; ++j) {
                counts[n][j+1] += choose;
                choose = choose*(cuts-j)/(j+1);
            }
        } while (next_permutation(p, p+n));
    }
}

Wide power(Word a, int n) {
    Wide r = 1;
    for (int i = 0; i < n; ++i) r *= a;
    return r;
}

int main() {
    enumerate();
    Word q[8]{};
    for (int j = 1; j <= 7; ++j) {
        Wide sum = 0;
        for (int n = 1; n <= 11; ++n)
            sum += counts[n][j]*power(denominator,n)*power(numerator,11-n);
        if (sum >= power(numerator,11)) return 4;
        q[j] = static_cast<Word>(1000000*sum/power(numerator,11));
        printf("q[%d] = %llu\n", j, q[j]);
    }
    Word weight[128]{};
    for (int h = 0; h < 128; ++h) {
        weight[h] = scale;
        int prev = 0;
        for (int j = 1; j <= 7; ++j) if (h & (1 << (j-1))) {
            weight[h] = weight[h]*q[j-prev]/1000000;
            prev = j;
        }
    }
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
            if (violations || !v[0]) return 3;
        }
        v.swap(next);
    }
    puts("PASS");
}
