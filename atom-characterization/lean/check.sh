#!/bin/sh
set -eu
cd "$(dirname "$0")"
out="$PWD/${1:-proof-build}"
mkdir "$out"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
for m in Dyadic Prefix Disjoint Realization Exclusion Crossing GeneralCover Success Functional Tight KTail Comparison Lists WordBound Realize Criterion Tables MedianCode MedianApply UpperCode
do
    lean -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
done
