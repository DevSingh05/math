#!/bin/sh
set -eu
cd "$(dirname "$0")"
out="$PWD/${1:-proof-build}"
mkdir "$out"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
for m in Cap Cone Transport Cascade Band Probe Profile Packets Narrow Frame Sharp Jets Spectrum Disk Roots Realize
do
    lean -j2 -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
done
