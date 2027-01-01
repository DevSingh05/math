#!/bin/sh
set -eu
cd "$(dirname "$0")"
out="$PWD/${1:-proof-build}"
mkdir "$out"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
for m in Dyadic Prefix Disjoint Realization Exclusion Crossing Success Functional KTail Lists WordBound Recover MovingData MovingHit HeavyList Scan ForecastList Main Point Diagonal Discrepancy Atomic Preserve
do
    lean -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
done
