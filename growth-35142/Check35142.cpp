// Integer certificate for L(35142) = L(31524) >= 47/4. No input.
// c++ -O3 -std=c++17 Check35142.cpp -o check35142
// Insertion and closure adapted from Z. Frazier, Hexagon 2612.02247v1,
// Definitions 3.6 and 4.1. Only the first m slots are active.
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
constexpr int budget = 16, width = budget + 1, cap = width + 1;

struct State {
    int m = 1;
    Byte q[cap]{};
    unsigned mask[cap]{};

    bool operator==(const State& v) const {
        return m == v.m && !memcmp(q, v.q, m)
               && !memcmp(mask, v.mask, m * sizeof(unsigned));
    }

    State insert(int s, int left, int right) const {
        int h = left + right - 1, z = s + left;
        State u;
        u.m = m + h;
        auto delta = [=](int d) { return d <= s ? d : d + h; };
        int parent[cap];
        for (int b = 0; b < u.m; ++b) {
            parent[b] = b < s ? b : (b < s + left + right ? s : b - h);
            for (int a = 0; a < b; ++a)
                if (mask[parent[b]] & (1u << parent[a])) u.mask[b] |= 1u << a;
        }
        for (int d = 1; d < m; ++d) {
            int i = delta(d), j = delta(q[d]);
            // Old increasing pair. q[d] = 0 means no pair.
            if (i > 0 && j > i) u.q[i] = max<int>(u.q[i], j);
            // New x3 to the left of an old increasing pair.
            if (d > s && z < i && i < j)
                for (int b = i; b < j; ++b)
                    u.mask[b] |= (1u << i) - (1u << z);
            // New x2 pairs with a value in a nonempty interior block.
            if (d < z) u.q[d] = max<int>(u.q[d], z);
        }

        // Close q right to left, using its growing upper endpoint.
        for (int d = u.m - 1; d > 0; --d)
            for (int e = d+1; e <= u.q[d] && e < u.m; ++e)
                u.q[d] = max(u.q[d], u.q[e]);

        // Close rows in increasing order. A bridge is possible at a iff
        // a < D and rows a and b have a common bit.
        for (int b = 1; b < u.m; ++b) {
            unsigned& row = u.mask[b];
            if (!row) continue;
            int D = b;
            while (D && u.q[D] <= b) --D;
            unsigned old;
            do {
                old = row;
                for (int a = 1; a < b; ++a) {
                    if (row & (1u << a)) row |= u.mask[a];
                    else if (a < D && (row & u.mask[a])) row |= 1u << a;
                }
            } while (row != old);
        }
        return u;
    }

    int truncate() {
        int cost = 0, k = 1;
        for (int j = 1; j < m; ++j) {
            cost += 1 + (q[j] && q[j] != q[j-1])
                      + (mask[j] && mask[j] != mask[j-1]);
            if (cost > budget) break;
            k = j + 1;
        }
        int e = m - k;
        m = k;
        for (int d = 1; d < k; ++d) q[d] = min<int>(q[d], k);
        return e;
    }
};

struct Hash {
    size_t operator()(const State& u) const {
        size_t v = u.m;
        for (int a = 1; a < u.m; ++a) v = 10007*v + 32*u.mask[a] + u.q[a];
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
    add(State{});
    vector<int> edges, offset;
    int counts[4]{};
    for (size_t i = 0; i < states.size(); ++i) {
        State a = states[i];
        offset.push_back(static_cast<int>(edges.size()));
        for (int s = 0; s < a.m; ++s) {
            if (a.mask[s]) continue;
            for (int op = 0; op < 4; ++op) {
                if (op == 0 && a.m == 1) continue;
                State b = a.insert(s, op & 1, op >> 1);
                int e = b.truncate();
                if (e > 3) continue;
                edges.push_back(4*add(b) + e);
                ++counts[e];
            }
        }
        if (states.size() > 1200000) return 1;
    }
    offset.push_back(static_cast<int>(edges.size()));
    int n = static_cast<int>(states.size());
    printf("States %d edges %zu\n", n, edges.size());
    printf("By exponent %d %d %d %d\n", counts[0], counts[1], counts[2], counts[3]);
    if (n != 1166906 || edges.size() != 33296196) return 1;

    constexpr Word weight[] = {1000, 100, 10, 1};
    constexpr Word divisor = 11750;
    vector<Word> v(n, 1000000000000ULL), next(n);
    for (int step = 1; step <= 290; ++step) {
        int violations = 0;
        for (int i = 0; i < n; ++i) {
            Wide sum = 0;
            for (int j = offset[i]; j < offset[i+1]; ++j) {
                int code = edges[j];
                sum += Wide(weight[code % 4]) * v[code / 4];
            }
            Wide r = sum / divisor;
            if (r >= (Wide(1) << 64)) return 2;
            next[i] = static_cast<Word>(r);
            if (next[i] < v[i]) ++violations;
        }
        if (step == 290) {
            auto [lo, hi] = minmax_element(v.begin(), v.end());
            printf("v289 min %llu max %llu\n", *lo, *hi);
            printf("Root %llu -> %llu violations %d\n", v[0], next[0], violations);
            if (violations || !v[0]) return 3;
        }
        v.swap(next);
    }
    puts("PASS");
}
