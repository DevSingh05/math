#!/bin/bash
# Rank 9: full rerun for 0 < k <= 185418133372 and -463066403167 <= k < 0.  Run from the cert/ directory.
#   ./run_rank9.sh scanA     scans k > 0 and then -139000000000 <= k < 0          (33 intervals)
#   ./run_rank9.sh scanB     scans -463066403167 <= k < -139000000000             (33 intervals)
#   ./run_rank9.sh post      coverage check, comparison with the saved files, exact stage, point certificates
#   ./run_rank9.sh           all three in sequence
# The 66 intervals are exactly those of the saved logs in r9/scan/ (the value printed by the scan depends,
# in the eighth decimal, on where an interval starts).  About 3.9 CPU-hours; scanA and scanB can run in
# parallel; every scan is resumable.
set -e
mkdir -p bin rerun9
[ -x bin/mordell ] || cc -O3 -o bin/mordell src/mordell.c -lm
scan_range () {  # SIGN LO HI
  a=$2
  while [ "$a" -le "$3" ]; do
    b=$((a + 9999999999)); if [ "$b" -gt "$3" ]; then b=$3; fi
    t="rerun9/scan_s$1_${a}_${b}"
    if [ ! -f "$t.done" ]; then ./bin/mordell scan "$1" "$a" "$b" 1.3 8.99 "$t.txt" > "$t.log" && touch "$t.done"; fi
    a=$((b + 1))
  done
}
part=${1:-all}
if [ "$part" = scanA ] || [ "$part" = all ]; then scan_range 1 1 185418133372; scan_range -1 1 139000000000; fi
if [ "$part" = scanB ] || [ "$part" = all ]; then scan_range -1 139000000001 463066403167; fi
if [ "$part" = post ] || [ "$part" = all ]; then
  python3 src/check_coverage.py rerun9/*.log
  n=0
  for f in r9/scan/*.log; do g="rerun9/$(basename "$f")"; cmp "$f" "$g"; n=$((n + 1)); done
  echo "all $n scan logs (counts, maxima, histograms) are identical to the saved logs"
  cat rerun9/scan_s*.txt | sort -n > rerun9/s1_sorted.txt
  sort -n r9/s1_all.txt | cmp - rerun9/s1_sorted.txt && echo "stage 1: the 41501 survivors and their values are identical to the saved file"
  ./bin/mordell deep 2.0 8.999 r9/s1_all.txt rerun9/s2_surv.txt rerun9/s2_all.txt
  cmp rerun9/s2_all.txt r9/s2_all.txt && echo "stage 2: identical to the saved file"
  echo "curves with bound >= 8.999 at Delta = 2.0:"; sort -n rerun9/s2_surv.txt
  echo "largest bound below 8.999: $(awk '$3<8.999{print $3}' rerun9/s2_all.txt | sort -n | tail -1)"
  python3 src/verify_points.py r9/points_rank9.json 9
fi
