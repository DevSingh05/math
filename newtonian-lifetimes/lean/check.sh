#!/bin/sh
set -eu
cd "$(dirname "$0")"
for source in Windows.lean Moments.lean Optimal.lean Matching.lean
do
    lake env lean -DwarningAsError=true "$source"
done
