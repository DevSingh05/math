#!/bin/bash
# Everything except the long scans (about one minute).  Run from the cert/ directory.
set -e
mkdir -p bin rerun
cc -O3 -o bin/mordell src/mordell.c -lm
./bin/mordell selftest 4000
python3 src/check_coverage.py r8/s1_pos.log r8/s1_neg.log r9/scan/*.log
./bin/mordell deep 2.0 6.999 r8/s1_all.txt rerun/q_s2_surv.txt rerun/q_s2_all.txt
cmp rerun/q_s2_all.txt r8/s2_all.txt && echo "rank 8, stage 2 reproduced"
./bin/mordell deep 2.5 6.999 r8/s2_surv.txt rerun/q_s3_surv.txt rerun/q_s3_all.txt
cmp rerun/q_s3_all.txt r8/s3_all.txt && echo "rank 8, stage 3 reproduced"
./bin/mordell deep 2.0 8.999 r9/s1_all.txt rerun/q9_s2_surv.txt rerun/q9_s2_all.txt
cmp rerun/q9_s2_all.txt r9/s2_all.txt && echo "rank 9, stage 2 reproduced"
python3 src/verify_points.py r8/points_ellrank.json 7
python3 src/verify_points.py r9/points_rank9.json 9
# the known rank-6 minima, as an end-to-end test of the whole pipeline
./bin/mordell scan  1 1 1400000 1.5 5.99 r6/pos.txt > r6/pos.log
./bin/mordell scan -1 1 1400000 1.5 5.99 r6/neg.txt > r6/neg.log
echo "rank >= 6 candidates with |k| <= 1400000: $(cat r6/pos.txt r6/neg.txt | tr '\n' ' ')"
