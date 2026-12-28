// Integer certificate for the finite test in Subdivision.
// Read the matrix list after verifying it with CheckPerron.py.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Compile this test with assertions enabled
#endif
using I = std::int64_t;
constexpr int limit = 24;

struct Test {
    int size = 0, beta = 0;
    int start[3]{}, p[3]{}, v[3]{};
    std::vector<int> word[3];
    int digit[limit][4]{}, cost[limit]{}, endpoint[limit]{};
    bool last[limit]{}, alive[limit][limit]{};
    I checked = 0;

    bool passes() {
        int maxCost = 0;
        for (int i = 0; i < 3; ++i) {
            int off = 0, h = 0;
            for (int letter : word[i]) {
                for (int b = 0; b < p[letter]; ++b) {
                    assert(off < 4*p[i]);
                    int s = start[i]+off/4;
                    digit[s][off%4] = start[letter]+b;
                    if (off%4 == 0) {
                        cost[s] = h;
                        maxCost = std::max(maxCost,std::abs(h));
                    }
                    ++off;
                }
                h += v[letter];
            }
            assert(off == 4*p[i] && h == beta*v[i]);
        }

        // Apply the affine height contraction 27 times from zero.
        // Keep the common factor beta^27. The error is at most maxCost
        // in this scaling. Thus an equal pair differs by at most 4*maxCost.
        assert(maxCost < 100000);
        I x[limit]{}, next[limit]{}, delta[limit]{}, scale = 1;
        for (int l = 0; l < 27; ++l) {
            for (int s = 0; s < size; ++s)
                next[s] = cost[s]*scale + x[digit[s][0]];
            scale *= beta;
            std::copy_n(next,size,x);
        }
        for (int s = 0; s < size; ++s)
            delta[s] = (last[s] ? endpoint[s]*scale : x[s+1]) - x[s];
        for (int s = 0; s < size; ++s)
            for(int t = 0; t < s; ++t)
                alive[s][t] = alive[t][s] = std::abs(delta[s]-delta[t]) <= 4*maxCost;

        // The diagonal is always false. Discard a pair as soon as
        // one digit sends it outside the set of remaining pairs.
        while (true) {
            bool changed = false, any = false;
            for(int s = 0; s < size; ++s) {
                for(int t = 0; t < s; ++t) if (alive[s][t]) {
                    for(int j = 0; j < 4; ++j) {
                        if (!alive[digit[s][j]][digit[t][j]]) {
                            alive[s][t] = alive[t][s] = false;
                            changed = true;
                            break;
                        }
                    }
                    any |= alive[s][t];
                }
            }
            if (!any) return true;
            if (!changed) return false;
        }
    }

    void enumerate(int i) {
        if (i == 3) {
            ++checked;
            assert(passes());
            return;
        }
        do { enumerate(i+1); }
        while (std::next_permutation(word[i].begin(),word[i].end()));
    }
};

int main() {
    I expected, total = 0, matrices = 0;
    while (std::cin >> expected) {
        Test a;
        for (int i = 0; i < 3; ++i) {
            std::cin >> a.p[i];
            assert(0 < a.p[i] && a.p[i] <= limit);
            a.start[i] = a.size;
            a.size += a.p[i];
        }
        assert(a.size <= limit);
        for (auto &w : a.word) for (int j = 0; j < 3; ++j) {
            int count = 0;
            std::cin >> count;
            assert(0 <= count && count <= 4*limit);
            w.insert(w.end(), count, j);
        }
        std::cin >> a.beta;
        assert(a.beta == 2 || a.beta == -2);
        for (int i = 0; i < 3; ++i) {
            std::cin >> a.v[i];
            assert(-100000 < a.v[i] && a.v[i] < 100000);
            int last = a.start[i] + a.p[i]-1;
            a.last[last] = true;
            a.endpoint[last] = a.v[i];
        }
        int unused;
        for (int j = 0; j < 3; ++j) std::cin >> unused;
        assert(std::cin);
        a.enumerate(0);
        assert(a.checked == expected);
        ++matrices;
        total += a.checked;
    }
    assert(std::cin.eof() && matrices == 365 && total == 10855611);
    std::cout << "Count matrices  " << matrices << "\n"
              << "Ordered substitutions tested  " << total << "\n"
              << "Nonempty final pair sets  0\n";
}
