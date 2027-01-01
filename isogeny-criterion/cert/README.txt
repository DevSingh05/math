Certificates and data scripts for
  "An explicit isogeny criterion for elliptic curves over the rationals"  (Dev Pratap Singh, 31 December 2026)

Notation and statement numbers refer to main.tex / main.pdf in the parent folder.
(D = (N N')^3 / gcd(N,N')^2.  Theorem 1.4 = bound (log D)^2 for D <= 10^48; Theorem 1.5 = general bound; Corollary 1.6 = surjectivity;
 Theorem 5.3 = master inequality; Proposition 1.8 and Section 9 = computations on the tables.)

------------------------------------------------------------------------------------------------
1. REQUIREMENTS
------------------------------------------------------------------------------------------------
  Python 3.10 or later with
      python-flint >= 0.6   (Arb ball arithmetic; used: 0.9.0)      certify.py, bounds.py, make_table.py
      mpmath       >= 1.3   (used: 1.4.1)                            ef_functions.py, sanity_ef.py
      numpy        >= 1.24  (used: 2.6.0)                            parse_ap.py, export_cols.py, check_allpairs.py, ...
  A C compiler for allpairs.c.  The program uses ARM NEON intrinsics (arm64, e.g. Apple silicon);
  on other machines use the reference loop of check_allpairs.py (slow) or port the 16-byte compare.
  Install:   python3 -m venv venv && ./venv/bin/pip install python-flint mpmath numpy

------------------------------------------------------------------------------------------------
2. INTERVAL-ARITHMETIC CERTIFICATES  (no data needed, about 3 seconds)
------------------------------------------------------------------------------------------------
  python certify.py            > certify.log      # must end with "ALL CERTIFIED", exit status 0
     [C1] Lemma 3.2: closed form of the archimedean term against rigorous integration of (2.8)
     [C2] Lemma 5.2: sigma_p(lambda) <= (4/3) log p  for all primes p, lambda in [1,3]; analytic bound at lambda = 3
     [C3] Theorem 1.4: inequality (6.1) against (6.2) on 2446 cells covering lambda in [2.260, 4.706]
          (log D from 9.58 to 48 log 10, D = (N N')^3/gcd(N,N')^2); minimal certified margin 0.1184
     [C4] numerical constants of the proof of Theorem 1.5 (Section 7)
  python certify.py C3                            # run a single block
  python bounds.py N N'                           # pair-specific bound from Theorem 5.3 for conductors N, N'
        e.g.  python bounds.py 193600 484128  ->  log D = 68.8595, (log D)^2 = 4741.6, pair-specific bound 4272.7

------------------------------------------------------------------------------------------------
3. NUMERICAL TEST OF THE EXPLICIT-FORMULA INEQUALITY (5.3), Remark 5.4   (about 35 seconds, not a proof)
------------------------------------------------------------------------------------------------
  python sanity_ef.py          > sanity_ef.log    # 63 lines "OK", none "VIOLATION"
  (seven pairs of semistable curves of conductor <= 37, nine values of lambda; a_p by point counting.)

------------------------------------------------------------------------------------------------
4. EXHAUSTIVE COMPARISON OF ALL PAIRS OF ISOGENY CLASSES OF CONDUCTOR < 500000
------------------------------------------------------------------------------------------------
  Data source: J. E. Cremona, Elliptic curve data, https://github.com/JohnCremona/ecdata ,
  directory aplist/, files aplist.00000-09999, aplist.10000-19999, ..., aplist.490000-499999 (50 files, 216 MB),
  revision 6fedd3ab463a70e52061ebc0b04832ad19fd2e01 (23 November 2026).
  One line per isogeny class: conductor, class label, then a_p for the 25 primes p < 100,
  with "+" or "-" in place of a_p when p divides the conductor.
  SHA-256 of each file: aplist.sha256.   SHA-256 of the concatenation in shell glob order: 
      87521138e492395dad51a83cdeb8af7a211c0bfbb8471105f9d49d88003aa9a3
  The data files are not shipped.

  sh fetch_data.sh DATA                              # download and verify checksums
  python -I parse_ap.py DATA/aplist DATA/ap          # -> DATA/ap_N.npy, ap_A.npy, ap_labels.txt ; prints
                                                     #    "classes 2164260 max N 499998 distinct N 295391"
  python -I export_cols.py DATA/ap DATA/cols.bin     # column-major byte table for the C program
  cc -O3 -o allpairs allpairs.c -lpthread
  python check_allpairs.py DATA ./allpairs           > check_allpairs.log   # "MATCH" (first 3000 classes)
  ./allpairs DATA/cols.bin 13 4 DATA/keep13.bin      > allpairs_histogram.txt
        arguments: table, KEEP (pairs whose first differing index is >= KEEP are written out; 13 means prime >= 43),
        number of threads, output file.  7.3 minutes on 4 cores.  Output: "hist t count" for t = 0..25, where t is
        the index of the first prime p_t < 100 (p_0 = 2, ..., p_24 = 97) with p_t not dividing N N' and
        a_p(E) != a_p(E'); t = 25 means no such prime below 100.  Then "total_pairs 2342009591670 expected 2342009591670".
  python firstdiff_pair.py                           > firstdiff_pair.log   # the two pairs with t = 25: 109 and 101
  python export_records.py DATA                      > record_pairs.txt     # all 279 pairs with least prime >= 71
  python make_table.py DATA                          > record_tables.md     # tables with the bounds of Theorems 1.4 and 5.3
        (the CM column of record_tables.md is a heuristic label from the vanishing of a_p at inert primes;
         the exact test is cm_check.py)
  python cm_check.py record_pairs.txt ALLCURVES_DIR  > cm_check.log         # exact CM test (j-invariants) for the classes
        of the record table; needs the corresponding files allcurves/allcurves.* of the same repository and revision.

  Checksums of the derived files produced here (for comparison):
      ap_A.npy    40100b884bec377ac39996dbdb91122c22165a722be3b84b7a27fc6b1da8046b
      ap_N.npy    4228b0be8c5e126a59432496ac5d09c86773df10f9cbf46e290bbe9e89b43b79
      cols.bin    3bcd62ac18d75313f88468b9a35624a6568d0cda563890bd32ebdf0fc0817efd
      keep13.bin  a13447d8699dde07eeb97b9257fbad0d2bb03cd34fccc87db7df69c7ce3533da   (790992 pairs; order of
                  records depends on thread scheduling, so this checksum need not reproduce; record_pairs.txt is sorted)

------------------------------------------------------------------------------------------------
5. FILES
------------------------------------------------------------------------------------------------
  certify.py  certify.log            interval-arithmetic certificates
  bounds.py                          pair-specific bound
  ef_functions.py  sanity_ef.py  sanity_ef.log     numerical test of (5.3)
  fetch_data.sh  aplist.sha256  parse_ap.py  export_cols.py
  allpairs.c  check_allpairs.py  check_allpairs.log  allpairs_histogram.txt
  firstdiff_pair.py  firstdiff_pair.log
  export_records.py  record_pairs.txt  make_table.py  record_tables.md  cm_check.py  cm_check.log
