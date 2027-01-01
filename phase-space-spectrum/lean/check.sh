#!/bin/sh
set -eu
cd "$(dirname "$0")"
out="$PWD/${1:-proof-build}"
mkdir "$out"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
for m in Combined Geometry Sections Alignment Frequencies Dimension BallRates Upper UpperRates Lift Lower Packing Exact Digits Spectrum Nonvacuity
do
    lean -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
done
