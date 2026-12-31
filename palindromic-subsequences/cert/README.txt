Programs, data and outputs for
"Palindromic subsequences of binary words avoiding 000 and 111: the lengths at which the 3/4 bound holds".

Requirements: a C compiler and Python 3 (standard library only). Run everything from this folder.

Build
  cc -O2 -o bb bb.c ; cc -O2 -o bbw bbw.c ; cc -O2 -o minlps minlps.c ; cc -O2 -o lpscheck lpscheck.c

Theorem 1.1 (LPS(W_m) = 22m+3)
  cert_W.json            rates and corrector tables for the staircases 4, 5, 6 (Appendix A of the note)
  verify_cert.py         python3 verify_cert.py cert_W.json 30 12      -> out/verify_cert_30_12.out   (about 30 s)
                         Part 1: conditions (C1)-(C3) for m = 1..12; Part 2: direct check and comparison with
                         dynamic programming for m = 1..30.
  domination_check.py    python3 domination_check.py 7                 -> out/domination_check_7.out
  stress_cert.py         conditions (C1)-(C3) at m = 13, 17, 25, 40, 64   -> out/stress_cert_13_64.out
  mkcert.py              regenerates cert_W.json (not needed for the proof)
  verify_all.py          part 3 checks the explicit palindrome of length 22m+3 for m <= 60
  review/                separately written checks: recheck.py (conditions (C1)-(C3) from their statement),
                         lps_dp.c (LPS(W_m) and LCS(W_m, reverse) for m <= 45, output lps_dp.log), steps12.py,
                         domination.py, lower.py, appendix_vs_json.py

Theorem 1.3 (exact values)
  m_exact_1_83.txt       n, m(n) for n <= 83;   m_table.txt: n <= 114;   witness_1_83.txt: a minimiser for each n <= 83
  bb.c, bbw.c            two implementations of the two-sided exhaustive search
                         bb N T mfile MODE [D R r]   (MODE 0 count, 1 stop at first);   bbw N T mfile [D R r]
  rerun_exhaustive.py    python3 rerun_exhaustive.py 83 ./bbw 4   (10 s)  -> out/rerun_exhaustive_bbw_83.out
                         python3 rerun_exhaustive.py 83 ./bb 4    (4 min) -> out/rerun_exhaustive_bb_83.out
  drive2.py              extension beyond 83: copy m_exact_1_83.txt to a new file T and run
                         python3 drive2.py T 114 6 20000          -> out/extend_84_114.out
                         (drive2.py as shipped calls ./bbw. In the saved log, lengths 84-91 were run with the same
                         driver calling ./bb with the extra argument 0 after the table file, and 92-114 with ./bbw;
                         n = 113 takes about an hour on 6 cores)
  minlps.c, run_min.sh   naive search, n <= 48                    -> out/naive_3_48.out
  brute_small.py         plain enumeration, n <= 24               -> out/brute_small.out
  out/minimizer_counts_1_70.out   numbers of minimisers (first letter 1) for n <= 70
  out/least_counterexample_36.out the three programs at n = 36 and the naive one at n = 31..35
  bball.c, mins/         all minimisers for 36 <= n <= 65 (and 70, 74), used to find the words below

  review2/               a third, separately written search (two.c with drive.py, drive84*.py; logs two_*.log,
                         table mtab_ref.txt identical to m_table.txt for n <= 114), plain enumeration without pruning
                         for n <= 43 (enum.c), a checker of the certificates read from the printed tables for m <= 60
                         (cert_check.py, cert_check_m60.out), wm_dp.c, words_check.c

Prior work: Theorem 1.1, Corollary 1.2, Theorem 1.3(a) and the values m(n), n <= 36, are due to T. Bezabeh,
https://github.com/bezthom/palindrome-36 (18 December 2026).

Theorem 1.4 (list of lengths)
  words_36_1325.txt      lines "n LPS predicted word": one word for each length 36..1325
  recipes_all.json, mkwords.py, pump.py, pump2.py   how the words are built
  verify_all.py          python3 verify_all.py                    -> out/verify_all.out
  lpscheck.c             ./lpscheck words_36_1325.txt             -> out/lpscheck.out
  lpslib.py              two routines for LPS (bit-parallel LCS with the reversal; interval recurrence)

Remark on Conjecture 17
  k17/bbk.c              ./bbk K NMAX ; outputs k17/k4.txt, k17/k5.txt ; k17/check_k17.py -> k17/check_k17.out
