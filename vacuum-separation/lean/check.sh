#!/bin/sh
set -eu
cd "$(dirname "$0")"
out="$PWD/${1:-proof-build}"
mkdir "$out"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
for m in Inference Ricci Polarization Sharp Grid Category Windows NoiseCost Decoding Ceilings Cap
do
    lean -j2 -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
done
