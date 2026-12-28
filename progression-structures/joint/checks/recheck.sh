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
for name in Centres Removal GapTree Valuations Discrete Roots Single Splitting Circle Return Transfer Jets Example; do
  cp "$root/lean/$name.lean" .
  lean -j2 -DwarningAsError=true -o "$name.olean" "$name.lean" >"$name.log" 2>&1 || { cat "$name.log"; exit 1; }
done
python3 "$here/audit.py" "$result"
for f in GapDemo StepTest; do
  python3 "$here/$f.py" >"$f.log"
  diff "$root/logs/$f.log" "$f.log"
  cat "$f.log"
done
