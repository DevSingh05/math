#!/bin/sh
set -eu
cd "$(dirname "$0")"
out="$PWD/${1:-proof-build}"
mkdir "$out"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
for m in Sharp Tail Traces OffDiagonal Weighted Tame Complete MatrixBound Scale Operator Energy Hardy Spacing PowerGap Widths Packing Cluster Construction Newton Barrier Sampling Budget Singular
do
    lean -j2 -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
done
