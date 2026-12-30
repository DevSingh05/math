#!/bin/sh
# Supply the root of a checkout of the math repository containing v3, v4 and v7.
set -eu
build=$(mktemp -d "${TMPDIR:-/tmp}/progression177.XXXXXXXX")
echo "Writing the new run under $build"
cd "$1/progression-discrepancy"
(cd v3
 PYTHONPATH=../checks python3 -B checks/Plateau.py --separate > "$build/Plateau.log"
 diff reports/Plateau.log "$build/Plateau.log"
 python3 -B checks/InspectAllocation.py > "$build/InspectAllocation.log"
 diff reports/InspectAllocation.log "$build/InspectAllocation.log"
 echo "Row bounds and coefficients agree.")
for name in EveryStep Margin; do
  python3 -B "v7/checks/$name.py" > "$build/$name.log"
  diff "v7/reports/$name.log" "$build/$name.log"
  tail -1 "$build/$name.log"
done
cd v4
for name in PhaseForward PhaseReverse; do
  c++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all "checks/$name.cpp" -o "$build/$name"
  "$build/$name" > "$build/$name.log"
  diff "reports/$name.log" "$build/$name.log"
  tail -1 "$build/$name.log"
done
cd ..
python3 -B v7/checks/Frequency.py > "$build/Frequency.log"
diff v7/reports/Frequency.log "$build/Frequency.log"
tail -1 "$build/Frequency.log"
