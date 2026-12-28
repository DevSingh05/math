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
for m in Eight Linear Long Near; do
  cp "$root/lean/$m.lean" .
  lean -j2 -DwarningAsError=true -o "$m.olean" "$m.lean" >"$m.log" 2>&1 || { cat "$m.log"; exit 1; }
done
python3 "$here/audit.py" "$result"
"${CXX:-c++}" -std=c++17 -O3 "$here/Screen.cpp" -o screen
python3 "$here/CheckIrrational.py" ./screen candidates.txt >CheckIrrational.log
python3 "$here/CheckGerm.py" <candidates.txt >CheckGerm.log
diff "$root/logs/CheckIrrational.log" CheckIrrational.log
diff "$root/logs/CheckGerm.log" CheckGerm.log
cat CheckIrrational.log
tail -1 CheckGerm.log
