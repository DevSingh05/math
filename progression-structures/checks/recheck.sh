#!/bin/sh
# Run with lake env sh /absolute/path/to/checks/recheck.sh in a built project.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
test -n "${LEAN_PATH:-}" || { echo 'Run in a matching Mathlib environment.'; exit 1; }
lean --version
result=$(mktemp -d "${TMPDIR:-/tmp}/progressions177.XXXXXXXX")
printf 'Writing the new run under %s\n' "$result"
LEAN_PATH="$result:$(python3 -c 'import os; print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))')"
export LEAN_PATH
cd "$result"
for m in Cancellation SingularGap Covered PrimeChain Aligned Finite Robust LargeSteps Content Three Orbit Threshold Five TorsionCheck Bridge Scales Phase Channels PhaseList Packing Windows Direct Sharp Seven Swap Offsets; do
  cp "$root/lean/$m.lean" .
  lean -j2 -DwarningAsError=true -o "$m.olean" "$m.lean" >"$m.log" 2>&1 || { cat "$m.log"; exit 1; }
done
python3 "$here/audit.py" "$result"
for test in CheckWalk CheckBlocks CheckSeven VerifySeven CheckSilver; do
  python3 "$here/$test.py" >"$test.log"
  diff "$root/logs/$test.log" "$test.log"
  cat "$test.log"
done

python3 "$here/CheckPerron.py" "$here/AllCases.txt" >CheckPerron.log
diff "$root/logs/CheckPerron.log" CheckPerron.log
cat CheckPerron.log
for test in Inventory Displacement Independent; do
  "${CXX:-c++}" -O3 -std=c++17 "$here/$test.cpp" -o "$test"
  "./$test" <"$here/AllCases.txt" >"$test.log"
  diff "$root/logs/$test.log" "$test.log"
  cat "$test.log"
done

for limit in 5 7 10; do
  python3 "$here/IndependentSilver.py" "$limit" >"IndependentSilver$limit.log"
  diff "$root/logs/IndependentSilver$limit.log" "IndependentSilver$limit.log"
  cat "IndependentSilver$limit.log"
done
