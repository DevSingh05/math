Certificates for "The smallest Mordell curves of rank 8 and 9" (Dev Pratap Singh, 1 January 2027)
====================================================================================================

E_k denotes the curve y^2 = x^3 + k.  All commands are run from this directory.

Requirements
  - a C compiler (cc) and python3 (standard library only) for everything used in the proofs;
  - PARI/GP through the Python package cypari, plus numpy, only for the independent checks
    (python3 -m venv v; v/bin/pip install cypari numpy; then use v/bin/python below).

What is proved by which file
  Theorem 1 (rank lower bounds, no hypothesis)
      r8/points_ellrank.json   730 curves: 7 or 8 rational points each and the matrix certificate of Lemma 9
      r9/points_rank9.json     9 curves: 9 rational points each with certificate
      python3 src/verify_points.py r8/points_ellrank.json 7     -> "verified 730 curves ... {7: 725, 8: 5}"
      python3 src/verify_points.py r9/points_rank9.json 9       -> "verified 9 curves ... {9: 9}"
  Theorem 2 (|k| <= 2520963512; uses the two cited theorems)
      r8/s1_pos.log, r8/s1_neg.log   logs of the two scans (Delta = 1.5, threshold 6.99), with histograms
      r8/s1_all.txt                  the 8438 values of k written out by the scans, with the scan value
      r8/s2_all.txt                  k, log N, B(E_k, 2.0) for these 8438
      r8/s3_all.txt                  k, log N, B(E_k, 2.5) for the 732 with B(E_k, 2.0) >= 6.999
      r8/census_rank_ge7.txt         the 730 values of k of rank >= 7: k, rank, B(2.0), B(2.5)
  Theorem 3 (0 < k <= 185418133372 and -463066403167 <= k < 0)
      r9/scan/*.log                  logs of the 66 scans (Delta = 1.3, threshold 8.99)
      r9/s1_all.txt                  the 41501 values written out
      r9/s2_all.txt                  k, log N, B(E_k, 2.0) for these; r9/s2_surv.txt: the nine with B >= 8.999

Rerunning
  ./run_quick.sh     about 1 minute: compiles, self-test of a_p, coverage check of all scan logs, all exact
                     stages (compared byte for byte with the saved files), both point certificates, and the
                     rank-6 test.  Saved output: quick_run.log
  ./run_rank8.sh     about 10 minutes: the two scans of the first range and everything after them, compared
                     with the saved files.  Saved output: rank8_run.log
  ./run_rank9.sh     about 4 to 5 CPU-hours (66 intervals, the same as in the saved logs; resumable): the
                     scans of the second range and the exact stage, compared with the saved files.
                     "./run_rank9.sh scanA" and "./run_rank9.sh scanB" run the two halves of the scan (they
                     can run in parallel); "./run_rank9.sh post" does the comparison.
                     Saved output of the comparison after a complete second run: rank9_rerun.log

The program
  bin/mordell scan SIGN LO HI DELTA THR OUT     all k = SIGN*j, LO <= j <= HI; writes k and the scan value
                                                when it is >= THR; prints counts and a histogram
  bin/mordell deep DELTA THR IN OUT [ALLOUT]    exact conductor and double precision for the k listed in IN
  bin/mordell selftest PMAX                     a_p from the sextic residue symbol against point counts

Coverage
  python3 src/check_coverage.py r8/s1_pos.log r8/s1_neg.log r9/scan/*.log
  recomputes the exact number of sixth-power-free integers in every scanned interval and checks that the
  intervals are contiguous from 1.  Expected totals: 2477987620 per sign (first range); 182257234852 (k > 0)
  and 455172321388 (k < 0) in the second range.

Independent checks (Section 7 of the paper); these need PARI/GP and are not part of any proof
  1  v/bin/python src/zero_check.py                          saved: r8/zero_check.log
  2  v/bin/python src/crosscheck.py 2.0 r8/s2_all.txt 2 out/cross_s2.txt      saved: r8/cross_s2.txt
     v/bin/python src/crosscheck.py 2.5 r8/two.txt 1 out/cross_two.txt        saved: r8/cross_two.txt
     v/bin/python src/crosscheck.py 2.0 r9/top.txt 2 out/cross_top.txt        saved: r9/cross_top.txt
     (columns: k, conductor, bound recomputed with PARI data, bound from mordell.c, difference)
  3  v/bin/python src/window_check.py 1.5 1:925210000:20000 1:1632190000:20000 -1:2520950000:13513 \
         -1:1300000000:20000 1:2000000000:20000 1:1:20000 -1:1:20000         saved: r8/window_check.log
     v/bin/python src/window_check.py 1.3 -1:463066390000:13168 1:185418120000:13373 -1:146796850000:10000 \
         1:99999990000:20000 -1:300000000000:10000                            saved: r9/window_check.log
  4, 6  python3 src/misc_checks.py                           saved: r8/misc_checks.log
  5  v/bin/python src/census_ellrank.py r8/s1_all.txt out/ellrank_8438.json   saved log: r8/ellrank_8438.log
     (columns: k, PARI lower bound, PARI upper bound, 2-rank of Sha from PARI, number of certified points)
     v/bin/python src/census_ellrank.py r9/s2_surv.txt out/points_rank9.json  saved log: r9/points_rank9.log
  7  part of run_quick.sh (r6/)
  8  v/bin/python src/teeth_check.py 9                       saved: r8/teeth_check.log
  Lemma 7 (conductor exponents at 2 and 3):  v/bin/python src/local23.py 60000   saved: r8/local23.log

The point certificates were produced by src/census_ellrank.py (points from PARI's ellrank, certificate by
src/points.py); src/verify_points.py does not use PARI.

SHA256SUMS lists checksums of every file in this folder.
