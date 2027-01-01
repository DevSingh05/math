/*
 * mordell.c -- explicit-formula upper bounds for the analytic rank of the Mordell curves
 *              E_k : y^2 = x^3 + k   (k a nonzero sixth-power-free integer, either sign).
 *
 * For Delta > 0 put L = 2*pi*Delta, X = e^L and
 *
 *   B(k,Delta) = (log N - 2 log(2 pi) - 2 gamma)/L + (2/L^2) (pi^2/6 - Li_2(e^-L))
 *                - (2/L) * sum_{p^m <= X} (log p) s_m(p) p^-m (1 - m log p / L),
 *
 * where N is the conductor, s_m(p) = alpha_p^m + beta_p^m at good primes and a_p^m at bad primes.
 * B(k,Delta) equals the sum of (sin(pi Delta g)/(pi Delta g))^2 over the ordinates g of all zeros
 * 1 + i g of L(E_k,s); if all g are real this is >= the order of vanishing at s = 1.
 *
 * Local data used (see the paper, Section 3):
 *   - p >= 5, p | k : additive reduction, conductor exponent 2, all s_m = 0;
 *   - p = 3         : additive, exponent 2 if v3 in {0,3} and u3 = +-1 mod 9; 3 if v3 in {0,3} otherwise; 5 if v3 in {1,2,4,5};
 *   - p = 2         : v2 odd: exponent 6; v2 even and u2 = 3 mod 4: exponent 4; v2 in {0,2}, u2 = 1 mod 4: exponent 2;
 *                     v2 = 4, u2 = 1 mod 4: good reduction with a_2 = 0;
 *   - good p = 2 mod 3 : a_p = 0;
 *   - good p = 1 mod 3 : a_p = -Tr(conj(chi_6(4k)) pi), pi = a + b*omega primary (a = 2, b = 0 mod 3), p = pi*conj(pi).
 *
 * Modes
 *   scan  SIGN LO HI DELTA THR OUT   : all kappa = SIGN*k, LO <= k <= HI; float32 tables; writes kappa with bound >= THR
 *                                      (uses the upper bound N <= 2^f2 3^f3 (|k|/(2^v2 3^v3))^2 for the conductor)
 *   deep  DELTA THR IN OUT [ALLOUT]  : exact conductor, double precision with compensated summation,
 *                                      a_p by Cornacchia + sextic residue symbol; writes kappa with bound >= THR to OUT
 *                                      and (optionally) every kappa with its conductor and bound to ALLOUT
 *   selftest PMAX                    : compares the sextic-symbol a_p with brute-force point counts for all p <= PMAX
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

typedef unsigned long long u64;
typedef long long i64;
typedef unsigned int u32;

static const double PI = 3.14159265358979323846264338327950288;
static const double EULER = 0.57721566490153286060651209008240243;

static double Lg, Xg;

/* ---------- small helpers ---------- */
static u64 mulmod(u64 a, u64 b, u64 p) { return (a * b) % p; }          /* valid for p < 2^32 */
static u64 powmod(u64 a, u64 e, u64 p) {
    u64 r = 1; a %= p;
    while (e) { if (e & 1) r = mulmod(r, a, p); a = mulmod(a, a, p); e >>= 1; }
    return r;
}
static u64 invmod(u64 a, u64 p) { return powmod(a, p - 2, p); }
static i64 smod(i64 a, i64 m) { i64 r = a % m; return r < 0 ? r + m : r; }

/* Li_2(x) for small 0 <= x < 0.2 by its power series */
static double li2_small(double x) {
    double s = 0, t = x; int n;
    for (n = 1; n < 200; n++) { s += t / ((double)n * n); t *= x; if (t < 1e-40) break; }
    return s;
}
static double archimedean(double L) {   /* everything in B except the log N / L term and the prime sum */
    return (-2.0 * log(2.0 * PI) - 2.0 * EULER) / L + (2.0 / (L * L)) * (PI * PI / 6.0 - li2_small(exp(-L)));
}

/* T(p; a_p) = sum_{m>=1, p^m <= X} log p * s_m / p^m * (1 - m log p / L), good reduction, trace a_p */
static double good_term(double p, double ap) {
    double lp = log(p), T = 0, pm = p, s0 = 2.0, s1 = ap; int m = 1;
    while (pm <= Xg) {
        double w = 1.0 - m * lp / Lg;
        if (w > 0) T += lp * s1 / pm * w;
        double s2 = ap * s1 - p * s0; s0 = s1; s1 = s2;
        pm *= p; m++;
    }
    return T;
}

/* ---------- primes ---------- */
static u32 *small_primes; static int n_small;
static void make_small_primes(u32 lim) {
    char *s = calloc(lim + 1, 1); u32 i, j; int n = 0;
    for (i = 2; (u64)i * i <= lim; i++) if (!s[i]) for (j = i * i; j <= lim; j += i) s[j] = 1;
    for (i = 2; i <= lim; i++) if (!s[i]) n++;
    small_primes = malloc(sizeof(u32) * (n + 1)); n_small = 0;
    for (i = 2; i <= lim; i++) if (!s[i]) small_primes[n_small++] = i;
    free(s);
}

/* ---------- brute-force a_p by sextic class (p = 1 mod 3, small p) ---------- */
/* fills ap_of_r[r] for r = 1..p-1 : a_p of y^2 = x^3 + r over F_p ; ap_of_r[0] = 0 (unused) */
static void brute_ap_table(u32 p, int *ap_of_r) {
    signed char *chi = malloc(p); u32 *cube = malloc(sizeof(u32) * p); u32 x, r;
    memset(chi, -1, p); chi[0] = 0;
    for (x = 1; x < p; x++) chi[(u64)x * x % p] = 1;
    for (x = 0; x < p; x++) cube[x] = (u32)((u64)x * x % p * x % p);
    if (p % 3 != 1) { for (r = 0; r < p; r++) ap_of_r[r] = 0; free(chi); free(cube); return; }
    /* primitive root */
    u32 g = 2;
    for (;; g++) {
        u32 m = p - 1, q, ok = 1;
        for (q = 2; (u64)q * q <= m; q++) if (m % q == 0) { if (powmod(g, (p - 1) / q, p) == 1) { ok = 0; break; } while (m % q == 0) m /= q; }
        if (ok && m > 1 && powmod(g, (p - 1) / m, p) == 1) ok = 0;
        if (ok) break;
    }
    int cls_ap[6]; u32 rep = 1; int j;
    for (j = 0; j < 6; j++) {
        int s = 0;
        for (x = 0; x < p; x++) { u32 v = cube[x] + rep; if (v >= p) v -= p; s += chi[v]; }
        cls_ap[j] = -s; rep = (u32)((u64)rep * g % p);
    }
    u32 cur = 1; u32 i;
    ap_of_r[0] = 0;
    for (i = 0; i < p - 1; i++) { ap_of_r[cur] = cls_ap[i % 6]; cur = (u32)((u64)cur * g % p); }
    free(chi); free(cube);
}

/* ---------- Cornacchia: primary pi = a + b*omega with p = a^2 - ab + b^2, a = 2 mod 3, b = 0 mod 3;
              w = image of omega in F_p (omega = -a/b mod pi) ---------- */
static int isqrt_exact(u64 n, u64 *r) { u64 s = (u64)sqrt((double)n); while (s * s > n) s--; while ((s + 1) * (s + 1) <= n) s++; *r = s; return s * s == n; }
static void primary_pi(u32 p, i64 *pa, i64 *pb, u32 *pw) {
    u64 t = 1, g;
    for (g = 2;; g++) { t = powmod(g, (p - 1) / 3, p); if (t != 1) break; }
    u64 s = (2 * t + 1) % p;              /* s^2 = -3 mod p */
    if (2 * s > p) s = p - s;
    u64 r0 = p, r1 = s;
    while (r1 * r1 >= p) { u64 r2 = r0 % r1; r0 = r1; r1 = r2; }
    u64 u = r1, v;
    if (!isqrt_exact((p - u * u) / 3, &v) || u * u + 3 * v * v != p) { fprintf(stderr, "cornacchia failed p=%u\n", p); exit(1); }
    i64 a = (i64)(u + v), b = (i64)(2 * v); int k;
    for (k = 0; k < 6; k++) {
        if (smod(a, 3) == 2 && smod(b, 3) == 0) break;
        if (k == 2) { a = -a; b = -b; }               /* after trying 1, w, w^2 switch to -1, -w, -w^2 */
        else { i64 na = -b, nb = a - b; a = na; b = nb; }
    }
    if (!(smod(a, 3) == 2 && smod(b, 3) == 0) || (u64)(a * a - a * b + b * b) != p) { fprintf(stderr, "primary failed p=%u\n", p); exit(1); }
    u64 w = mulmod((u64)smod(-a, p), invmod((u64)smod(b, p), p), p);
    if ((w * w + w + 1) % p != 0) { fprintf(stderr, "omega failed p=%u\n", p); exit(1); }
    *pa = a; *pb = b; *pw = (u32)w;
}
/* a_p of y^2 = x^3 + kappa for good p = 1 mod 3, given (a,b,w) */
static inline i64 ap_sextic(u32 p, i64 a, i64 b, u32 w, u64 kmodp) {
    u64 z = powmod(4 * kmodp % p, (p - 1) / 6, p);
    u64 w2 = (u64)w * w % p;
    if (z == 1) return -(2 * a - b);
    if (z == w) return a - 2 * b;
    if (z == w2) return a + b;
    if (z == p - 1) return 2 * a - b;
    if (z == p - w) return 2 * b - a;
    if (z == p - w2) return -(a + b);
    fprintf(stderr, "sextic class failed p=%u\n", p); exit(1);
}

/* ---------- local data at 2 and 3 ---------- */
static int val_i64(i64 k, int q, i64 *unit) { int v = 0; while (k % q == 0) { k /= q; v++; } *unit = k; return v; }
/* returns conductor exponent at 2; *good = 1 iff good reduction at 2 */
static int f2_of(int v2, int u2mod4, int *good) {
    *good = 0;
    if (v2 & 1) return 6;
    if (u2mod4 == 3) return 4;
    if (v2 == 4) { *good = 1; return 0; }
    return 2;
}
static int f3_of(int v3, int u3mod9) {
    if (v3 == 0 || v3 == 3) return (u3mod9 == 1 || u3mod9 == 8) ? 2 : 3;
    return 5;
}

/* =====================================================================================
 * scan mode
 * ===================================================================================== */
typedef struct { u32 period; u32 ext; float *w; } ptab;

static ptab make_tab(u32 period, const double *vals) {
    ptab t; u32 reps = (8192 + period - 1) / period, i, j;
    t.period = period; t.ext = period * reps; t.w = malloc(sizeof(float) * t.ext);
    for (j = 0; j < reps; j++) for (i = 0; i < period; i++) t.w[j * period + i] = (float)vals[i];
    return t;
}

static int do_scan(int argc, char **argv) {
    if (argc < 8) { fprintf(stderr, "scan SIGN LO HI DELTA THR OUT\n"); return 1; }
    int sign = atoi(argv[2]); i64 lo = atoll(argv[3]), hi = atoll(argv[4]);
    double Delta = atof(argv[5]), thr = atof(argv[6]); const char *outname = argv[7];
    Lg = 2 * PI * Delta; Xg = exp(Lg);
    make_small_primes((u32)Xg + 10);
    int ntab = 0; ptab *tabs = malloc(sizeof(ptab) * (n_small + 4));
    double *vals = malloc(sizeof(double) * 7000); int i;
    /* table for 2 : period 512 */
    for (i = 0; i < 512; i++) {
        if (i % 64 == 0) { vals[i] = -1e4; continue; }
        i64 u; int v2 = val_i64(i, 2, &u), good; int f2 = f2_of(v2, (int)(u & 3), &good);
        double c = (f2 - 2.0 * v2) * log(2.0) / Lg;
        if (good) c += -(2.0 / Lg) * good_term(2.0, 0.0);
        vals[i] = c;
    }
    tabs[ntab++] = make_tab(512, vals);
    /* table for 3 : period 6561 */
    for (i = 0; i < 6561; i++) {
        if (i % 729 == 0) { vals[i] = -1e4; continue; }
        i64 u; int v3 = val_i64(i, 3, &u); int f3 = f3_of(v3, (int)(u % 9));
        vals[i] = (f3 - 2.0 * v3) * log(3.0) / Lg;
    }
    tabs[ntab++] = make_tab(6561, vals);
    /* primes >= 5 */
    int *apr = malloc(sizeof(int) * ((u32)Xg + 16)); double *pv = malloc(sizeof(double) * ((u32)Xg + 16));
    for (i = 0; i < n_small; i++) {
        u32 p = small_primes[i], r; if (p < 5) continue;
        if (p % 3 == 2) {
            if ((double)p * p > Xg) continue;          /* no contribution at all */
            double c = -(2.0 / Lg) * good_term(p, 0.0);
            pv[0] = 0; for (r = 1; r < p; r++) pv[r] = c;
        } else {
            brute_ap_table(p, apr);
            double c6[6]; int a6[6], n6 = 0, j;
            pv[0] = 0;
            for (r = 1; r < p; r++) {
                for (j = 0; j < n6; j++) if (a6[j] == apr[r]) break;
                if (j == n6) { if (n6 >= 6) { fprintf(stderr, "more than 6 traces p=%u\n", p); return 1; } a6[n6] = apr[r]; c6[n6] = -(2.0 / Lg) * good_term(p, apr[r]); n6++; }
                pv[r] = c6[j];
            }
        }
        tabs[ntab++] = make_tab(p, pv);
    }
    const double arch = archimedean(Lg);
    const int B = 8192; float *acc = malloc(sizeof(float) * B);
    FILE *out = fopen(outname, "w"); if (!out) { perror("out"); return 1; }
    /* sixth powers q^6 <= hi of primes q >= 5 (q = 2, 3 are handled by the tables of period 512 and 6561) */
    i64 sixth[64]; int nsixth = 0;
    { int q; for (q = 5; q < 2000; q += 2) { int d, pr = 1; for (d = 3; d * d <= q; d += 2) if (q % d == 0) pr = 0; if (!pr) continue;
        double q6 = pow((double)q, 6.0); if (q6 > (double)hi + 0.5) break; sixth[nsixth++] = (i64)q * q * q * q * q * q; } }
    u64 nsurv = 0, ntot = 0, nskip = 0; double maxval = -1e9; i64 argmax = 0;
    u64 hist[64]; memset(hist, 0, sizeof(hist));
    i64 k0;
    for (k0 = lo; k0 <= hi; k0 += B) {
        int n = (int)((hi - k0 + 1 < B) ? (hi - k0 + 1) : B);
        /* block of kappa: for sign=+1 kappa = k0 + i ; for sign=-1 kappa = -(k0+n-1) + i, i.e. increasing kappa */
        i64 kap0 = (sign > 0) ? k0 : -(k0 + n - 1);
        double maxabs = (double)(k0 + n - 1);
        float base = (float)(2.0 * log(maxabs) / Lg + arch);
        int t;
        for (i = 0; i < n; i++) acc[i] = base;
        for (t = 0; t < ntab; t++) {
            const ptab *T = &tabs[t]; u32 pos = (u32)smod(kap0, (i64)T->ext); int done = 0;
            while (done < n) {
                int len = (int)(T->ext - pos); if (len > n - done) len = n - done;
                const float *w = T->w + pos; float *a = acc + done; int j;
                for (j = 0; j < len; j++) a[j] += w[j];
                done += len; pos = 0;
            }
        }
        for (t = 0; t < nsixth; t++) {
            i64 q = sixth[t]; i64 first = kap0 + smod(-kap0, q);
            for (; first < kap0 + n; first += q) acc[first - kap0] -= 1e4f;
        }
        for (i = 0; i < n; i++) {
            float v = acc[i];
            if (v < -5000.0f) { nskip++; continue; }
            if (kap0 + i == 0) continue;
            ntot++;
            int hb = (int)floorf(v * 4.0f) + 8; if (hb < 0) hb = 0; if (hb > 63) hb = 63; hist[hb]++;
            if (v > maxval) { maxval = v; argmax = kap0 + i; }
            if (v >= thr) { fprintf(out, "%lld %.5f\n", (long long)(kap0 + i), v); nsurv++; }
        }
    }
    fclose(out);
    printf("scan sign=%d k in [%lld,%lld] Delta=%.4f X=%.1f tables=%d thr=%.4f\n", sign, lo, hi, Delta, Xg, ntab, thr);
    printf("sixth-power-free curves=%llu skipped(not sixth-power-free)=%llu survivors=%llu max=%.5f at kappa=%lld\n", ntot, nskip, nsurv, maxval, argmax);
    printf("histogram of bound (bin width 0.25, bin start : count):\n");
    for (i = 0; i < 64; i++) if (hist[i]) printf("  %6.2f : %llu\n", (i - 8) / 4.0, hist[i]);
    return 0;
}

/* =====================================================================================
 * deep mode
 * ===================================================================================== */
typedef struct { i64 kap; u32 res3; double logN; double sum, comp; int good2; int skip; u64 Nlo; double Nd; } curve;

static inline void nadd(curve *c, double x) {   /* Neumaier compensated summation */
    double t = c->sum + x;
    if (fabs(c->sum) >= fabs(x)) c->comp += (c->sum - t) + x; else c->comp += (x - t) + c->sum;
    c->sum = t;
}

static int do_deep(int argc, char **argv) {
    if (argc < 6) { fprintf(stderr, "deep DELTA THR IN OUT [ALLOUT]\n"); return 1; }
    double Delta = atof(argv[2]), thr = atof(argv[3]);
    Lg = 2 * PI * Delta; Xg = exp(Lg);
    if (Xg >= 4294967295.0) { fprintf(stderr, "X too large for 32-bit primes\n"); return 1; }
    FILE *in = fopen(argv[4], "r"); if (!in) { perror("in"); return 1; }
    int cap = 1 << 16, nc = 0; curve *cs = malloc(sizeof(curve) * cap); char line[256];
    while (fgets(line, sizeof line, in)) {
        i64 kk; if (sscanf(line, "%lld", &kk) != 1) continue;
        if (nc == cap) { cap *= 2; cs = realloc(cs, sizeof(curve) * cap); }
        memset(&cs[nc], 0, sizeof(curve)); cs[nc].kap = kk; nc++;
    }
    fclose(in);
    make_small_primes(1100000);     /* trial division is complete for |kappa| < 1.21e12 */
    int i;
    /* exact conductor */
    for (i = 0; i < nc; i++) {
        curve *c = &cs[i]; i64 k = c->kap, u; if (k == 0) { c->skip = 1; continue; }
        int v2 = val_i64(k, 2, &u); int u2m4 = (int)smod(u, 4);
        int v3 = val_i64(k, 3, &u); i64 u3 = k; while (u3 % 3 == 0) u3 /= 3; int u3m9 = (int)smod(u3, 9);
        if (v2 >= 6 || v3 >= 6) { c->skip = 1; continue; }
        int good2; int f2 = f2_of(v2, u2m4, &good2); int f3 = f3_of(v3, u3m9);
        c->good2 = good2;
        double logN = f2 * log(2.0) + f3 * log(3.0);
        u64 m = (u64)(k < 0 ? -k : k); while (m % 2 == 0) m /= 2; while (m % 3 == 0) m /= 3;
        int j;
        for (j = 2; j < n_small && (u64)small_primes[j] * small_primes[j] <= m; j++) {
            u32 p = small_primes[j];
            if (m % p == 0) { int e = 0; while (m % p == 0) { m /= p; e++; } if (e >= 6) c->skip = 1; logN += 2.0 * log((double)p); }
        }
        if (m > 1) { if ((double)m > 1.21e12) { fprintf(stderr, "cofactor too large\n"); return 1; } logN += 2.0 * log((double)m); }
        c->logN = logN;
    }
    /* p = 2 : good reduction case */
    {
        double T2 = good_term(2.0, 0.0);
        for (i = 0; i < nc; i++) if (!cs[i].skip && cs[i].good2) nadd(&cs[i], T2);
    }
    /* primes >= 5 by segmented sieve */
    u32 Xi = (u32)floor(Xg);
    const u32 SEG = 1 << 18; char *seg = malloc(SEG);
    u64 base; u64 nprimes = 0;
    for (base = 0; base <= Xi; base += SEG) {
        u64 top = base + SEG - 1; if (top > Xi) top = Xi;
        memset(seg, 0, SEG);
        int j;
        for (j = 0; j < n_small; j++) {
            u64 p = small_primes[j]; if (p * p > top) break;
            u64 st = ((base + p - 1) / p) * p; if (st < p * p) st = p * p;
            for (; st <= top; st += p) seg[st - base] = 1;
        }
        u64 n;
        for (n = (base < 5 ? 5 : base); n <= top; n++) {
            if (seg[n - base]) continue;
            u32 p = (u32)n; nprimes++;
            if (p % 3 == 2) {
                if ((double)p * p > Xg) continue;
                double T = good_term(p, 0.0);
                for (i = 0; i < nc; i++) { curve *c = &cs[i]; if (c->skip) continue; if (smod(c->kap, p) != 0) nadd(c, T); }
            } else {
                i64 a, b; u32 w; primary_pi(p, &a, &b, &w);
                double lp = log((double)p); int single = ((double)p * p > Xg);
                double w1 = lp / p * (1.0 - lp / Lg);
                for (i = 0; i < nc; i++) {
                    curve *c = &cs[i]; if (c->skip) continue;
                    u64 r = (u64)smod(c->kap, p); if (r == 0) continue;
                    i64 ap = ap_sextic(p, a, b, w, r);
                    if (single) nadd(c, (double)ap * w1); else nadd(c, good_term(p, (double)ap));
                }
            }
        }
    }
    FILE *out = fopen(argv[5], "w"); FILE *all = (argc > 6) ? fopen(argv[6], "w") : NULL;
    const double arch = archimedean(Lg); int nsurv = 0, nsk = 0; double mx = -1e9; i64 amx = 0;
    for (i = 0; i < nc; i++) {
        curve *c = &cs[i]; if (c->skip) { nsk++; continue; }
        double S = c->sum + c->comp;
        double Bv = c->logN / Lg + arch - (2.0 / Lg) * S;
        if (Bv > mx) { mx = Bv; amx = c->kap; }
        if (all) fprintf(all, "%lld %.12f %.9f\n", (long long)c->kap, c->logN, Bv);
        if (Bv >= thr) { fprintf(out, "%lld %.9f\n", (long long)c->kap, Bv); nsurv++; }
    }
    fclose(out); if (all) fclose(all);
    printf("deep Delta=%.4f X=%u primes(>=5)=%llu curves=%d skipped=%d thr=%.6f survivors=%d max=%.9f at kappa=%lld\n",
           Delta, Xi, nprimes, nc, nsk, thr, nsurv, mx, amx);
    return 0;
}

static int do_selftest(int argc, char **argv) {
    u32 pmax = (argc > 2) ? (u32)atoi(argv[2]) : 3000; make_small_primes(pmax);
    int *apr = malloc(sizeof(int) * (pmax + 16)); int i; u64 checked = 0;
    for (i = 2; i < n_small; i++) {
        u32 p = small_primes[i], r; if (p % 3 != 1) continue;
        brute_ap_table(p, apr);
        i64 a, b; u32 w; primary_pi(p, &a, &b, &w);
        for (r = 1; r < p; r++) {
            i64 ap = ap_sextic(p, a, b, w, r);
            if (ap != apr[r]) { printf("MISMATCH p=%u r=%u brute=%d sextic=%lld\n", p, r, apr[r], ap); return 1; }
            checked++;
        }
    }
    printf("selftest ok: sextic-symbol a_p equals brute-force point count for all p = 1 mod 3, p <= %u, all residues (%llu pairs)\n", pmax, checked);
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "modes: scan, deep, selftest\n"); return 1; }
    if (!strcmp(argv[1], "scan")) return do_scan(argc, argv);
    if (!strcmp(argv[1], "deep")) return do_deep(argc, argv);
    if (!strcmp(argv[1], "selftest")) return do_selftest(argc, argv);
    return 1;
}
