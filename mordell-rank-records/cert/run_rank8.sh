#!/bin/bash
# Rank 7 and 8: full rerun for |k| <= 2520963512.  Run from the cert/ directory.
# Needs a C compiler and python3 (standard library).  About 7 to 10 minutes of CPU for the two scans.
set -e
mkdir -p bin rerun
cc -O3 -o bin/mordell src/mordell.c -lm
./bin/mordell selftest 4000
./bin/mordell scan  1 1 2520963512 1.5 6.99 rerun/s1_pos.txt > rerun/s1_pos.log
./bin/mordell scan -1 1 2520963512 1.5 6.99 rerun/s1_neg.txt > rerun/s1_neg.log
python3 src/check_coverage.py rerun/s1_pos.log rerun/s1_neg.log
cat rerun/s1_pos.txt rerun/s1_neg.txt > rerun/s1_all.txt
cmp rerun/s1_all.txt r8/s1_all.txt && echo "stage 1: the 8438 survivors and their values are identical to the saved file"
./bin/mordell deep 2.0 6.999 rerun/s1_all.txt rerun/s2_surv.txt rerun/s2_all.txt
./bin/mordell deep 2.5 6.999 rerun/s2_surv.txt rerun/s3_surv.txt rerun/s3_all.txt
cmp rerun/s2_all.txt r8/s2_all.txt && cmp rerun/s3_all.txt r8/s3_all.txt && echo "stages 2 and 3: identical to the saved files"
echo "curves with bound >= 6.999 after Delta = 2.5: $(wc -l < rerun/s3_surv.txt)"
echo "largest bound at Delta = 2.0 among curves with bound < 8.2: $(awk '$3<8.2{print $3}' rerun/s2_all.txt | sort -n | tail -1)"
echo "curves with bound >= 8.2 at Delta = 2.0:"; awk '$3>=8.2' rerun/s2_all.txt
python3 src/verify_points.py r8/points_ellrank.json 7
cut -d' ' -f1 rerun/s3_surv.txt | sort -n > rerun/list_a.txt
python3 -c "
import json; d=json.load(open('r8/points_ellrank.json')); print('\n'.join(map(str,sorted(map(int,d)))))" > rerun/list_b.txt
cmp rerun/list_a.txt rerun/list_b.txt && echo "the 730 curves with certified points are exactly the 730 survivors"
