#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
test -n "${LEAN_PATH:-}" || { echo 'Run using lake env in a built Mathlib project.'; exit 1; }
build=$(mktemp -d "${TMPDIR:-/tmp}/fourth-edition.XXXXXXXX")
echo "New log directory $build"
LEAN_PATH="$build:$(python3 -c 'import os; print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))')"
export LEAN_PATH
cd "$build"
for m in Repeat Slice Keep Lanes Weighted Shadow AllProducts FourthPower Padding Chords; do
 cp "$here/../../lean/$m.lean" .
done
cp "$here/../../v3/lean/ChargeWeights.lean" .
cp "$here"/New*.lean .
for m in NewMargin NewDigits Repeat Slice Keep Lanes Weighted Shadow AllProducts FourthPower Padding Chords ChargeWeights NewCount; do
 lean -j2 -DwarningAsError=true -o "$m.olean" "$m.lean" >"$m.log" 2>&1 || { cat "$m.log"; exit 1; }
done
for m in NewMargin NewDigits NewCount; do diff "$here/../reports/$m.log" "$m.log"; done
echo 'All three new dependency reports agree.'
